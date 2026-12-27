import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace FreePower

/-!
# Normalized coefficients

The recursion makes the two adjacent coefficient lists and the
polar derivative available without division.
-/

section Ring

variable {R : Type*} [CommRing R]

def tail (a : ℕ → R) (k : ℕ) := a (k+1)

def bin : ℕ → (ℕ → R) → R[X]
  | 0, a => C (a 0)
  | m+1, a => bin m a + X * bin m (tail a)

lemma bin_eval (m : ℕ) (a : ℕ → R) (z : R) :
    (bin (m+1) a).eval z = (bin m a).eval z + z * (bin m (tail a)).eval z := by
  rw [bin,eval_add,eval_mul,eval_X]

lemma bin_degree (n : ℕ) (a : ℕ → R) : (bin n a).natDegree ≤ n := by
  by_cases hr : Subsingleton R
  · have : bin n a = 0 := Subsingleton.elim _ _
    simp [this]
  have := not_subsingleton_iff_nontrivial.mp hr
  induction n generalizing a with
  | zero => simp [bin]
  | succ n ih =>
    rw [bin]
    apply (natDegree_add_le _ _).trans
    refine max_le ((ih a).trans (Nat.le_succ _)) (natDegree_mul_le.trans ?_)
    rw [natDegree_X,add_comm]
    exact Nat.add_le_add_right (ih _) _

lemma bin_coeff (n : ℕ) (a : ℕ → R) (k : ℕ) :
    (bin n a).coeff k = (n.choose k : R) * a k := by
  induction n generalizing k a with
  | zero =>
    cases k <;> simp [bin,coeff_C]
  | succ n ih =>
    rw [bin,coeff_add]
    cases k with
    | zero => simp [ih]
    | succ k =>
      rw [coeff_X_mul,ih,ih,Nat.choose_succ_succ,Nat.cast_add, add_mul, add_comm]
      rfl

lemma bin_sum (n : ℕ) (a : ℕ → R) :
    bin n a = ∑ k ∈ range (n+1), C ((n.choose k:R) * a k) * X^k := by
  apply (as_sum_range_C_mul_X_pow' _ (Nat.lt_succ_of_le (bin_degree n a))).trans
  simp only [bin_coeff]

lemma bin_congr (n : ℕ) {a b : ℕ → R} (h : ∀ k ≤ n, a k = b k) :
    bin n a = bin n b := by
  rw [bin_sum,bin_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [h k (Nat.le_of_lt_succ (mem_range.mp hk))]

lemma bin_const (n : ℕ) (c : R) : bin n (fun _ => c) = C c * (1+X)^n := by
  induction n with
  | zero => simp [bin]
  | succ n ih =>
    rw [bin, show tail (fun _ : ℕ => c) = fun _ => c by rfl, ih, pow_succ]
    ring

lemma bin_top (n : ℕ) (a : ℕ → R) : (bin n a).coeff n = a n := by
  simp [bin_coeff]

lemma bin_nat {n : ℕ} {a : ℕ → R} (h : a n ≠ 0) : (bin n a).natDegree = n :=
  le_antisymm (bin_degree _ _) (le_natDegree_of_ne_zero ((bin_top n a).trans_ne h))

lemma bin_ne {n : ℕ} {a : ℕ → R} (h : a n ≠ 0) : bin n a ≠ 0 := by
  intro he
  apply h
  rw [← bin_top n a,he,coeff_zero]

lemma bin_eval_zero (n : ℕ) (a : ℕ → R) : (bin n a).eval 0 = a 0 := by
  simp [← coeff_zero_eq_eval_zero,bin_coeff]

lemma bin_derivative (m : ℕ) (a : ℕ → R) :
    derivative (bin (m+1) a) = C ((m:R)+1) * bin m (tail a) := by
  induction m generalizing a with
  | zero => simp [bin,tail]
  | succ m ih =>
    rw [bin, derivative_add, derivative_mul, derivative_X, ih, ih, bin, Nat.cast_succ]
    simp only [map_add,map_one]
    ring

lemma bin_mix (n : ℕ) (a b : ℕ → R) (c d : R) :
    bin n (fun k => c * a k + d * b k) = C c * bin n a + C d * bin n b := by
  ext k
  rw [bin_coeff, coeff_add, coeff_C_mul, coeff_C_mul, bin_coeff, bin_coeff]
  ring

lemma bin_eval_mix (n : ℕ) (a b : ℕ → R) (c d z : R) :
    (bin n (fun k => c * a k + d * b k)).eval z =
      c * (bin n a).eval z + d * (bin n b).eval z := by
  rw [bin_mix,eval_add,eval_mul,eval_mul,eval_C,eval_C]

lemma bin_map {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ) (a : ℕ → R) :
    (bin n a).map f = bin n (fun k => f (a k)) := by
  ext k
  rw [coeff_map,bin_coeff,bin_coeff,map_mul,map_natCast]

end Ring

def Positive (n : ℕ) (a : ℕ → ℝ) : Prop := ∀ k ≤ n, 0 < a k

def Simple (p : ℝ[X]) : Prop := p.Splits ∧ p.roots.Nodup

def Good (n : ℕ) (a : ℕ → ℝ) : Prop := Positive n a ∧ Simple (bin n a)

def power (a : ℕ → ℝ) (t : ℝ) (k : ℕ) := a k ^ t

variable {m n : ℕ} {a : ℕ → ℝ}

lemma Positive.top (h : Positive n a) : a n ≠ 0 := (h n le_rfl).ne'

lemma Positive.pow (h : Positive n a) (t : ℝ) : Positive n (power a t) :=
  fun k hk => Real.rpow_pos_of_pos (h k hk) t

lemma Positive.tail (h : Positive (m+1) a) : Positive m (FreePower.tail a) :=
  fun k hk => h (k+1) (by omega)

lemma Positive.eval {x : ℝ} (h : Positive n a) (hx : 0 ≤ x) :
    0 < (bin n a).eval x := by
  induction n generalizing a with
  | zero =>
    rw [bin,eval_C]
    exact h _ le_rfl
  | succ n ih =>
    rw [bin_eval]
    exact add_pos_of_pos_of_nonneg (ih (fun k hk => h _ (by omega)))
      (mul_nonneg hx (ih h.tail).le)

lemma Positive.root_neg (h : Positive n a) {x : ℝ} (hx : (bin n a).eval x = 0) : x < 0 :=
  lt_of_not_ge fun h' => (h.eval h').ne' hx

lemma Simple.card {p : ℝ[X]} (h : Simple p) :
    p.roots.toFinset.card = p.natDegree :=
  (Multiset.toFinset_card_of_nodup h.2).trans (splits_iff_card_roots.mp h.1)

lemma simple_of_card {p : ℝ[X]} (h : p.natDegree ≤ p.roots.toFinset.card) : Simple p := by
  have h1 := Multiset.toFinset_card_le p.roots
  have h2 := card_roots' p
  exact ⟨splits_iff_card_roots.mpr (by omega),
    Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega)⟩

lemma Simple.regular {p : ℝ[X]} (h : Simple p) (hn : p ≠ 0) {x : ℝ}
    (hx : p.eval x = 0) : p.derivative.eval x ≠ 0 := by
  intro he
  have hh := Multiset.nodup_iff_count_le_one.mp h.2 x
  rw [count_roots] at hh
  exact hh.not_gt ((one_lt_rootMultiplicity_iff_isRoot hn).mpr ⟨hx, he⟩)

lemma simple_intro {p : ℝ[X]} (hp : p.Splits) (hn : p ≠ 0)
    (hr : ∀ x : ℝ, p.eval x = 0 → p.derivative.eval x ≠ 0) : Simple p := by
  refine ⟨hp,Multiset.nodup_iff_count_le_one.mpr ?_⟩
  intro x
  rw [count_roots]
  apply le_of_not_gt
  rw [one_lt_rootMultiplicity_iff_isRoot hn]
  exact fun h => hr x h.1 h.2

lemma Good.tail (ha : Good (m+1) a) : Good m (FreePower.tail a) := by
  refine ⟨ha.1.tail, simple_of_card ?_⟩
  have hc := card_roots_toFinset_le_derivative (bin (m+1) a)
  rw [ha.2.card,bin_nat ha.1.top,bin_derivative,roots_C_mul _ (by positivity)] at hc
  rw [bin_nat ha.1.tail.top]
  omega

lemma good_one (h : Positive 1 a) : Good 1 a := by
  have hd := bin_nat h.top
  refine ⟨h, simple_intro (Splits.of_natDegree_le_one hd.le) (bin_ne h.top) ?_⟩
  intro x _
  rw [show (1:ℕ) = 0+1 by rfl, bin_derivative]
  simpa [bin,tail] using h.top

end FreePower
