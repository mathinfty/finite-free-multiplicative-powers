import ComplexRoots

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace FreePower

/-!
# Splitting off one variable in a half-plane

For the polar derivative we use the elementary estimate
$2\Re q-1\le |q|^2$ with $q=(z-v)/(z-\xi)$.
The bound handles degree drops and both boundary conventions.
-/

variable {c : Bool} {z v : ℂ}

private lemma gap (hz : Upper c z) (hv : Upper c v) (s : Multiset ℂ)
    (hs : ∀ w ∈ s, ¬ Upper c w) :
    ∃ b : ℝ, b ≤ z.im ∧ b < v.im ∧ ∀ w ∈ s, w.im ≤ b := by
  induction s using Multiset.induction_on with
  | empty =>
    exact ⟨min z.im (v.im-1), min_le_left _ _,
      lt_of_le_of_lt (min_le_right _ _) (by linarith), by simp⟩
  | cons w s ih =>
    simp only [Multiset.forall_mem_cons] at hs ⊢
    obtain ⟨b,hb,hbv,hbs⟩ := ih hs.2
    have hw := hs.1
    have hwz : w.im ≤ z.im ∧ w.im < v.im := by
      cases c <;> simp only [upper_closed,upper_open,not_le,not_lt] at hw hz hv <;>
        constructor <;> linarith
    exact ⟨max b w.im,max_le hb hwz.1,max_lt hbv hwz.2,le_max_right _ _,
      fun u hu => le_max_of_le_left (hbs u hu)⟩

private lemma point_bound (δ q w : ℂ) {b : ℝ} (hb : b ≤ z.im)
    (hw : w.im ≤ b) (he : δ = (z-w)*q) :
    (z.im-b)*(2*q.re-1) ≤ δ.im*q.re-δ.re*q.im := by
  have hs : 2*q.re-1 ≤ q.re^2+q.im^2 := by
    nlinarith [sq_nonneg (q.re-1),sq_nonneg q.im]
  calc
    _ ≤ (z.im-b)*(q.re^2+q.im^2) := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hb)
    _ ≤ (z.im-w.im)*(q.re^2+q.im^2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by rw [he,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im]; ring

private lemma sum_bound (δ : ℂ) {b : ℝ} (hb : b ≤ z.im) (s : Multiset ℂ)
    (hs : ∀ w ∈ s, w.im ≤ b) (hne : ∀ w ∈ s, z ≠ w) :
    let q := δ * (s.map fun w => 1 / (z - w)).sum
    (z.im-b)*(2*q.re-s.card) ≤ δ.im*q.re-δ.re*q.im := by
  dsimp
  induction s using Multiset.induction_on with
  | empty => simp
  | cons w s ih =>
    simp only [Multiset.forall_mem_cons] at hs hne
    have hp := point_bound δ (δ*(1/(z-w))) w hb hs.1 (by
      have hd := sub_ne_zero.mpr hne.1
      field_simp)
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, mul_add,
      Complex.add_re, Complex.add_im, Nat.cast_add, Nat.cast_one]
    linarith only [ih hs.2 hne.2,hp]

lemma polar_ne {p : ℂ[X]} (hp : Stable c p) (hz : Upper c z) (hv : Upper c v)
    {n : ℕ} (hn : 0 < n) (hd : p.natDegree ≤ n) :
    (z-v)*(p.derivative.eval z/p.eval z) ≠ (n:ℂ) := by
  intro he
  have hvz := hp z hz
  obtain ⟨b,hb,hbv,hbs⟩ := gap hz hv p.roots (fun w hw h => hp w h (isRoot_of_mem_roots hw))
  have ht := sum_bound (z-v) hb p.roots hbs (by
    rintro w hw rfl
    exact hvz (isRoot_of_mem_roots hw))
  dsimp only at ht
  rw [← (IsAlgClosed.splits p).eval_derivative_div_eval_of_ne_zero hvz,he,
    Complex.natCast_re,Complex.natCast_im,Complex.sub_im] at ht
  have hc : (p.roots.card : ℝ) ≤ n := by exact_mod_cast (card_roots' p).trans hd
  have h1 := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hb)
  have h2 := mul_lt_mul_of_pos_right hbv (show (0:ℝ) < n by exact_mod_cast hn)
  linarith only [ht,h1,h2]

variable {m : ℕ}

lemma split_at {a : ℕ → ℂ} (hp : Stable c (bin (m+1) a)) (hv : Upper c v) :
    Stable c (bin m a + C v * bin m (tail a)) := by
  intro w hw he
  rw [eval_add,eval_mul,eval_C] at he
  apply polar_ne hp hw hv (Nat.succ_pos m) (bin_degree _ _)
  have hn := hp w hw
  rw [← mul_div_assoc, div_eq_iff hn, bin_eval, bin_derivative, eval_mul, eval_C, Nat.cast_succ]
  linear_combination -((m:ℂ)+1)*he

lemma split_strict {a : ℕ → ℝ} (ha : Good (m+1) a) (hv : 0 < v.im) :
    Stable true (cx (bin m a) + C v * cx (bin m (tail a))) := by
  have hu := stable_cx ha.2.1 (bin_ne ha.1.top)
  rw [cx_bin] at hu
  have hs := split_at hu (upper_open.mpr hv)
  intro w hw he
  rcases (upper_closed.mp hw).eq_or_lt with heq | hgt
  · let x := w.re
    have hx : w = (x : ℂ) := Complex.ext rfl heq.symm
    rw [hx,eval_add,eval_mul,eval_C,cx_real,cx_real] at he
    have him := congrArg Complex.im he
    simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
      Complex.zero_im,mul_zero,zero_add] at him
    have hb := (mul_eq_zero.mp him).resolve_left hv.ne'
    rw [hb,Complex.ofReal_zero,mul_zero,add_zero,Complex.ofReal_eq_zero] at he
    have hr : (bin (m+1) a).eval x = 0 := by rw [bin_eval,he,hb,mul_zero,add_zero]
    apply ha.2.regular (bin_ne ha.1.top) hr
    rw [bin_derivative,eval_mul,hb,mul_zero]
  · rw [cx_bin,cx_bin] at he
    exact hs w (upper_open.mpr hgt) he

end FreePower
