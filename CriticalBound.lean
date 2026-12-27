import Motion
import Extrema

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace FreePower

/-! # Compactness of the critical locus -/

open Set

private lemma multiset_nonpos (l : Multiset ℝ) (hl : ∀ y ∈ l, y ≤ 0) : l.sum ≤ 0 := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons y l ih =>
    rw [Multiset.sum_cons]
    rw [Multiset.forall_mem_cons] at hl
    exact add_nonpos hl.1 (ih hl.2)

variable {m : ℕ} {a : ℕ → ℝ} {x t : ℝ}

lemma root_bound (hm : 0 < m) (h : Good m a) (hx : (bin m a).eval x = 0) :
    -((m.choose (m-1):ℝ)*a (m-1) / a m) ≤ x := by
  have he := h.2.1.nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
  rw [nextCoeff_of_natDegree_pos (hm.trans_eq (bin_nat h.1.top).symm),
    bin_nat h.1.top,bin_coeff,bin_lead h.1] at he
  rw [he,neg_mul,neg_div,neg_neg,mul_div_cancel_left₀ _ h.1.top]
  have hx' := (mem_roots (bin_ne h.1.top)).mpr (show (bin m a).IsRoot x from hx)
  rw [← Multiset.cons_erase hx',Multiset.sum_cons]
  exact add_le_of_nonpos_right (multiset_nonpos _ (fun y hy =>
    (h.1.root_neg (isRoot_of_mem_roots (Multiset.mem_of_mem_erase hy))).le))

lemma critical_bound (hm : 0 < m) (ha : Positive (m+1) a)
    (hg : ∀ s ∈ Ioc (0:ℝ) 1, Good m (power (tail (flow s a)) t)) :
    ∃ L : ℝ, ∀ s ∈ Ioc (0:ℝ) 1, ∀ x, critical m a t s x = 0 → x ∈ Icc L 0 := by
  let c := fun s => power (tail (flow s a)) t
  let f := fun s => -((m.choose (m-1):ℝ)*c s (m-1) / c s m)
  have hf : ContinuousOn f (Icc 0 1) := by
    intro s hs
    have h := flow_positive hs ha
    have hc : ∀ k ≤ m, ContinuousAt (fun r => c r k) s :=
      fun k hk => continuous_power t (k+1) (h _ (by omega))
    exact ((continuousAt_const.mul (hc _ (Nat.sub_le m 1))).div
      (hc m le_rfl) (h.tail.pow t).top).neg.continuousWithinAt
  obtain ⟨L,hL⟩ := isCompact_Icc.bddBelow_image hf
  refine ⟨L,fun s hs x hx => ?_⟩
  have hlow : L ≤ f s := hL (mem_image_of_mem f (Ioc_subset_Icc_self hs))
  exact ⟨hlow.trans (root_bound hm (hg s hs) hx),((hg s hs).1.root_neg hx).le⟩

lemma start_zero (m : ℕ) (a : ℕ → ℝ) (t : ℝ)
    (hx : critical m a t 0 x = 0) : value (m+1) a t 0 x = 0 := by
  rw [critical,slope,flow_start] at hx
  change (bin m (fun _ => (a 0)^t)).eval x = 0 at hx
  rw [bin_const,eval_mul,eval_C,eval_pow] at hx
  rw [value,flow_start]
  change (bin (m+1) (fun _ => (a 0)^t)).eval x = 0
  rw [bin_const,eval_mul,eval_C,eval_pow,pow_succ,← mul_assoc,hx,zero_mul]

end FreePower
