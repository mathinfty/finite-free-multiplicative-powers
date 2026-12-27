import ComplexRoots

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace FreePower

/-!
# Closedness with no degree hypothesis on the limit

The norm inequality controls evaluation at any real point by evaluation
at a fixed point in the open upper half-plane. The same constant works
even for a sequence losing leading or trailing coefficients.
-/

open Filter Topology Set

variable {n : ℕ} {P : ℝ[X]} {z : ℂ}

def ratio (x : ℝ) (z : ℂ) : ℝ := 1 + ‖(x:ℂ)-z‖ / z.im

lemma ratio_one (x : ℝ) (hz : 0 < z.im) : 1 ≤ ratio x z := by
  rw [ratio,le_add_iff_nonneg_right]
  positivity

lemma ratio_linear (x r : ℝ) (hz : 0 < z.im) :
    ‖(x:ℂ)-(r:ℂ)‖ ≤ ratio x z * ‖z-(r:ℂ)‖ := by
  have h0 := Complex.abs_im_le_norm (z-(r:ℂ))
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero,abs_of_pos hz] at h0
  have h1 := mul_le_mul_of_nonneg_left h0 (show 0 ≤ ‖(x:ℂ)-z‖/z.im by positivity)
  rw [div_mul_cancel₀ _ hz.ne'] at h1
  rw [show (x:ℂ)-(r:ℂ) = ((x:ℂ)-z)+(z-(r:ℂ)) by ring]
  exact (norm_add_le _ _).trans (by unfold ratio; linarith)

lemma ratio_poly (x : ℝ) (hz : 0 < z.im) (hp : P.Splits) (hd : P.natDegree ≤ n) :
    ‖(cx P).eval (x:ℂ)‖ ≤ ratio x z ^ n * ‖(cx P).eval z‖ := by
  have hone := ratio_one x hz
  induction n generalizing P with
  | zero =>
    obtain ⟨r,rfl⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero hd)
    simp [cx]
  | succ n ih =>
    by_cases hd' : P.natDegree ≤ n
    · exact (ih hp hd').trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hone (Nat.le_succ n)) (norm_nonneg _))
    have hn : P ≠ 0 := by intro h; simp [h] at hd'
    obtain ⟨r,hr⟩ := hp.exists_eval_eq_zero (by
      simpa using degree_ne_of_natDegree_ne (p:=P) (show P.natDegree ≠ 0 by omega))
    obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr (show P.IsRoot r from hr)
    have hs := hp.of_dvd hn (show Q ∣ P by rw [hQ]; exact dvd_mul_left _ _)
    have hq : Q ≠ 0 := by intro h; simp [hQ,h] at hn
    rw [hQ,natDegree_mul (X_sub_C_ne_zero r) hq,natDegree_X_sub_C] at hd
    have he := mul_le_mul (ratio_linear x r hz) (ih hs (show Q.natDegree ≤ n by omega))
      (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _))
    rw [hQ]
    simp only [cx,Polynomial.map_mul,Polynomial.map_sub,map_X,map_C,eval_mul,eval_sub,
      eval_X,eval_C,Complex.ofRealHom_eq_coe,norm_mul,pow_succ] at he ⊢
    exact he.trans_eq (by ring)

lemma splits_limit {q : ℝ → ℝ[X]}
    (hc : ∀ z : ℂ, ContinuousAt (fun s => (cx (q s)).eval z) 0)
    (hd : ∀ s, (q s).natDegree ≤ n)
    (hs : ∀ᶠ r in 𝓝[>] (0:ℝ), (q r).Splits) :
    (q 0).Splits := by
  by_cases hn : q 0 = 0
  · rw [hn]
    exact Splits.zero
  apply splits_cx
  intro z hz he
  apply hn
  apply Polynomial.funext
  intro x
  have hle : ‖(cx (q 0)).eval (x:ℂ)‖ ≤ ratio x z ^ n * ‖(cx (q 0)).eval z‖ := by
    refine le_of_tendsto_of_tendsto (b:=𝓝[>] (0:ℝ))
      ((hc (x:ℂ)).norm.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.mul ((hc z).norm.tendsto.mono_left nhdsWithin_le_nhds)) ?_
    filter_upwards [hs] with r hr
    exact ratio_poly x (upper_open.mp hz) hr (hd r)
  rw [he,norm_zero,mul_zero,cx_real,norm_le_zero_iff,Complex.ofReal_eq_zero] at hle
  rw [eval_zero,hle]

end FreePower
