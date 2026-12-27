import Split

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace FreePower

/-!
# Diagonal composition with a negative-rooted polynomial

The symbol is written in the binomial basis. The input acted on
by the diagonal operator uses ordinary coefficients.
-/

def diagEval (n : ℕ) (a : ℕ → ℂ) (q : ℝ[X]) (z : ℂ) :=
  ∑ k ∈ range (n+1), a k * ↑(q.coeff k) * z^k

variable {m n : ℕ} {q : ℝ[X]} {c : Bool} {z : ℂ}

lemma bin_apply {R : Type*} [CommRing R] (n : ℕ) (a : ℕ → R) (x : R) :
    (bin n a).eval x = ∑ k ∈ range (n+1), (n.choose k:R)*a k*x^k := by
  rw [eval_eq_sum,sum_over_range' _ (by simp) _ (Nat.lt_succ_of_le (bin_degree n a))]
  simp only [bin_coeff]

lemma diagEval_bin (n : ℕ) (a : ℕ → ℂ) (b : ℕ → ℝ) (z : ℂ) :
    diagEval n a (bin n b) z = (bin n (fun k => a k * ↑(b k))).eval z := by
  rw [diagEval,bin_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [bin_coeff,Complex.ofReal_mul,Complex.ofReal_natCast]
  ring

lemma diagEval_step (a : ℕ → ℂ) (z : ℂ) (x : ℝ) (hd : q.natDegree = m) :
    diagEval (m+1) a ((X - C x) * q) z =
      diagEval m (fun k => -(x:ℂ)*a k + z*tail a k) q z := by
  rw [diagEval,sub_mul]
  simp only [coeff_sub,coeff_C_mul,Complex.ofReal_sub,Complex.ofReal_mul,mul_sub,sub_mul]
  rw [sum_sub_distrib,sum_range_succ',sum_range_succ _ (m+1)]
  have hq := coeff_eq_zero_of_natDegree_lt (show q.natDegree < m+1 by omega)
  simp [hq]
  rw [← sum_sub_distrib,diagEval]
  refine sum_congr rfl fun k _ => ?_
  rw [pow_succ,tail]
  ring

theorem diagEval_ne (a : ℕ → ℂ) (ha : Stable c (bin n a)) (hz : Upper c z)
    (hs : q.Splits) (hd : q.natDegree = n) (hn : q ≠ 0)
    (hr : ∀ x : ℝ, q.eval x = 0 → x < 0) : diagEval n a q z ≠ 0 := by
  induction n generalizing q a with
  | zero =>
    obtain ⟨x,rfl⟩ := natDegree_eq_zero.mp hd
    have h := ha z hz
    simp [bin] at h
    simp [diagEval,h,show x ≠ 0 by intro he; simp [he] at hn]
  | succ m ih =>
    obtain ⟨x,hx⟩ := hs.exists_eval_eq_zero (by
      simpa using degree_ne_of_natDegree_ne (p:=q) (show q.natDegree ≠ 0 by omega))
    have hneg := hr x hx
    obtain ⟨p,hp⟩ := (dvd_iff_isRoot.mpr (show q.IsRoot x from hx))
    have hs' := hs.of_dvd hn (show p ∣ q by rw [hp]; exact dvd_mul_left _ _)
    have hn' : p ≠ 0 := by intro h; simp [hp,h] at hn
    have hd' : p.natDegree = m := by
      rw [hp,natDegree_mul (X_sub_C_ne_zero x) hn',natDegree_X_sub_C] at hd
      omega
    have hr' : ∀ y : ℝ, p.eval y = 0 → y < 0 := by
      intro y hy
      exact hr y (by rw [hp,eval_mul,hy,mul_zero])
    rw [hp,diagEval_step a z x hd']
    refine ih _ ?_ hs' hd' hn' hr'
    have hv := hz.rescale (neg_pos.mpr hneg)
    have hnv : -(x:ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hneg.ne)
    have hu := stable_rescale (split_at ha hv) hnv
    rw [Complex.ofReal_neg] at hu
    rw [bin_mix]
    rwa [mul_add,← mul_assoc,← C_mul,mul_div_cancel₀ _ hnv] at hu

theorem compose {a : ℕ → ℂ} {b : ℕ → ℝ} (ha : Stable c (bin n a))
    (hb : Positive n b) (hs : (bin n b).Splits) :
    Stable c (bin n (fun k => a k * ↑(b k))) := by
  intro z hz
  rw [← diagEval_bin]
  exact diagEval_ne _ ha hz hs (bin_nat hb.top) (bin_ne hb.top)
    (fun _ hx => hb.root_neg hx)

theorem compose_real {a b : ℕ → ℝ} (ha : (bin n a).Splits) (hn : bin n a ≠ 0)
    (hb : Positive n b) (hs : (bin n b).Splits) :
    (bin n (fun k => a k * b k)).Splits := by
  apply splits_cx
  have hu := stable_cx ha hn
  rw [cx_bin] at hu ⊢
  change Stable false (bin n (fun k => ↑(a k*b k)))
  simpa only [liftSeq,Complex.ofReal_mul] using compose hu hb hs

end FreePower
