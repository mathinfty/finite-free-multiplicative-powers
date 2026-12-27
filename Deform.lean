import BinomialBasis

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace FreePower

/-!
# Affine motion of the input parameters

For a product of (1+λᵢX), replace each λᵢ by (1−s)+sλᵢ.
The coefficient recursion avoids both division by s and choices of root order.
-/

def flow (s : ℝ) (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => a 0
  | k+1 => (1-s)*flow s a k + s*flow s (tail a) k

variable {n m : ℕ} {s x : ℝ} {a : ℕ → ℝ}

@[simp] lemma flow_start (a : ℕ → ℝ) : flow 0 a = fun _ => a 0 := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => rw [flow,ih]; ring

@[simp] lemma flow_end (a : ℕ → ℝ) : flow 1 a = a := by
  funext k
  induction k generalizing a with
  | zero => rfl
  | succ k ih => simp [flow,ih,tail]

lemma flow_tail (s : ℝ) (a : ℕ → ℝ) :
    tail (flow s a) = fun k => (1-s)*flow s a k + s*flow s (tail a) k := by
  funext k
  rw [tail,flow]

lemma flow_positive (hs : s ∈ Set.Icc (0:ℝ) 1) (ha : Positive n a) :
    Positive n (flow s a) := by
  induction n generalizing a with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    subst k
    exact ha 0 le_rfl
  | succ n ih =>
    intro k hk
    cases k with
    | zero => exact ha _ (Nat.zero_le _)
    | succ k =>
      have h1 := ih (a:=a) (fun j hj => ha _ (by omega)) k (by omega)
      have h2 := ih ha.tail k (by omega)
      rw [flow]
      rcases hs.1.eq_or_lt with he | hlt
      · subst s
        simpa using ha 0 (Nat.zero_le _)
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2) h1.le)
        (mul_pos hlt h2)

lemma flow_eval (n : ℕ) (a : ℕ → ℝ) (h : 1+(1-s)*x ≠ 0) :
    (bin n (flow s a)).eval x =
      (1+(1-s)*x)^n * (bin n a).eval (s*x/(1+(1-s)*x)) := by
  induction n generalizing a with
  | zero => simp [bin,flow]
  | succ m ih =>
    rw [bin_eval,flow_tail,bin_eval_mix,ih,ih,bin_eval,pow_succ]
    field_simp
    ring

lemma flow_good (hs : s ∈ Set.Ioc (0:ℝ) 1) (ha : Good n a) : Good n (flow s a) := by
  classical
  have hp := flow_positive (Set.Ioc_subset_Icc_self hs) ha.1
  refine ⟨hp, simple_of_card ?_⟩
  let f := fun x : ℝ => x / (s-(1-s)*x)
  let g := fun y : ℝ => s*y / (1+(1-s)*y)
  have hx : ∀ r ∈ (bin n a).roots.toFinset, (bin n a).eval r = 0 :=
    fun _ hr => isRoot_of_mem_roots (Multiset.mem_toFinset.mp hr)
  have he : ∀ r ∈ (bin n a).roots.toFinset,
      1+(1-s)*f r ≠ 0 ∧ g (f r) = r := by
    intro r hr
    have h1 := ha.1.root_neg (hx r hr)
    have hs0 := hs.1
    have hd : 0 < s-(1-s)*r := sub_pos.mpr
      (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.2) h1.le) hs0)
    have hv : 1+(1-s)*f r = s/(s-(1-s)*r) := by unfold f; field_simp; ring
    refine ⟨by rw [hv]; positivity, ?_⟩
    unfold g
    rw [hv]
    unfold f
    field_simp
    rw [mul_comm r (1-s),mul_div_cancel_right₀ _ hd.ne']
  rw [bin_nat hp.top]
  apply le_trans (ha.2.card.trans (bin_nat ha.1.top)).ge
  apply card_le_card_of_injOn f
  · intro r hr
    rw [Finset.mem_coe,Multiset.mem_toFinset,mem_roots (bin_ne hp.top),IsRoot,
      flow_eval _ _ (he r hr).1]
    change _ * (bin n a).eval (g (f r)) = _
    rw [(he r hr).2,hx r hr,mul_zero]
  · intro r hr y hy h
    exact ((he r hr).2.symm.trans (congrArg g h)).trans (he y hy).2

lemma flow_continuous (a : ℕ → ℝ) (k : ℕ) : Continuous (fun s => flow s a k) := by
  induction k generalizing a with
  | zero => exact continuous_const
  | succ k ih =>
    simp_rw [flow]
    exact ((continuous_const.sub continuous_id').mul (ih _)).add (continuous_id'.mul (ih _))

lemma flow_deriv (a : ℕ → ℝ) (k : ℕ) (s : ℝ) :
    ∃ d : ℝ, HasDerivAt (fun r => flow r a k) d s ∧
      s*d = k*(flow s a k-flow s a (k-1)) := by
  induction k generalizing a with
  | zero => exact ⟨0,hasDerivAt_const _ _,by simp⟩
  | succ k ih =>
    obtain ⟨d,hd,he⟩ := ih a
    obtain ⟨d',hd',he'⟩ := ih (tail a)
    have hs := hasDerivAt_id' s
    have ha := ((hs.const_sub 1).mul hd).add (hs.mul hd')
    refine ⟨_,ha,?_⟩
    · simp only [Nat.cast_succ,Nat.succ_sub_one]
      rw [flow]
      cases k with
      | zero =>
        simp only [Nat.cast_zero,zero_mul] at he he' ⊢
        linear_combination (1-s)*he + s*he'
      | succ k =>
        simp only [Nat.succ_sub_one] at he he'
        rw [flow] at he
        rw [flow]
        linear_combination (1-s)*he + s*he'

end FreePower
