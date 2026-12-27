import StrictPower
import Approximate

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace FreePower

/-! # Powering normalized coefficients, including both ends of the cone -/

open Filter Topology

def normalized (n : ℕ) (P : ℝ[X]) (k : ℕ) := P.coeff k / n.choose k

def transform (n : ℕ) (t : ℝ) (P : ℝ[X]) := bin n (power (normalized n P) t)

variable {n : ℕ} {a : ℕ → ℝ} {P : ℝ[X]} {t : ℝ}

lemma normalized_bin (n : ℕ) (a : ℕ → ℝ) {k : ℕ} (hk : k ≤ n) :
    normalized n (bin n a) k = a k := by
  rw [normalized,bin_coeff]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne')

lemma bin_normalized (h : P.natDegree ≤ n) : bin n (normalized n P) = P := by
  ext k
  by_cases hk : k ≤ n
  · rw [bin_coeff,normalized,mul_div_cancel₀ _
      (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne')]
  · rw [coeff_eq_zero_of_natDegree_lt ((bin_degree _ _).trans_lt (not_le.mp hk)),
      coeff_eq_zero_of_natDegree_lt (h.trans_lt (not_le.mp hk))]

lemma transform_bin (n : ℕ) (t : ℝ) (a : ℕ → ℝ) :
    transform n t (bin n a) = bin n (power a t) := by
  apply bin_congr
  intro k hk
  rw [power,power,normalized_bin _ _ hk]

lemma Nice.good (hp : Nice n P) : Good n (normalized n P) := by
  refine ⟨fun k hk => div_pos (hp.2.1 _ hk) (Nat.cast_pos.mpr (Nat.choose_pos hk)),?_⟩
  rw [bin_normalized hp.1]
  exact hp.2.2

private lemma cx_bin_continuous (n : ℕ) (z : ℂ) (a : ℝ → ℕ → ℂ)
    (h : ∀ k, ContinuousAt (fun s => a s k) 0) :
    ContinuousAt (fun s => (bin n (a s)).eval z) 0 := by
  induction n generalizing a with
  | zero =>
    simp only [bin,eval_C]
    exact h 0
  | succ m ih =>
    simp only [bin_eval]
    exact (ih a h).add (continuousAt_const.mul
      (ih (fun s => tail (a s)) (fun k => h (k+1))))

lemma transform_closed (n : ℕ) (ht : 0 ≤ t) :
    ClosedRule (fun P => (transform n t P).Splits) := by
  intro q hq hs
  refine splits_limit (q:=fun s => transform n t (q s)) ?_ (fun _ => bin_degree _ _) hs
  intro z
  simp only [transform,cx_bin]
  apply cx_bin_continuous
  intro k
  have h : ContinuousAt (fun s => normalized n (q s) k) 0 :=
    (hq k).div_const _
  exact Complex.continuous_ofReal.continuousAt.comp (h.rpow_const (Or.inr ht))

theorem transform_splits (hn : 2 ≤ n) (hp : Admissible n P)
    (ht : (∃ j : ℕ, t = (j:ℝ)) ∨ (n:ℝ)-2 ≤ t) : (transform n t P).Splits := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h0 : 0 ≤ t := by
    rcases ht with ⟨j,rfl⟩ | h
    · positivity
    · linarith
  apply (transform_closed n h0).extend _ hp
  intro Q hq
  have hg := hq.good
  have hcase : (∃ j : ℕ, t = (j:ℝ)) ∨ (n:ℝ)-2 < t := by
    rcases ht with h|h
    · exact Or.inl h
    rcases h.eq_or_lt with e|g
    · exact Or.inl ⟨n-2,by rw [Nat.cast_sub hn,Nat.cast_ofNat]; exact e.symm⟩
    · exact Or.inr g
  rcases hcase with ⟨j,rfl⟩|h
  · exact integer_power hg.1 hg.2.1 j
  · exact (strict_power (by omega) hg h).2.1

lemma bin_admissible (ha : ∀ k ≤ n, 0 ≤ a k) (hs : (bin n a).Splits)
    (hp : ∃ k ≤ n, 0 < a k) : Admissible n (bin n a) := by
  refine ⟨bin_degree _ _,hs,?_⟩
  intro x hx
  rw [bin_apply]
  apply sum_pos'
  · intro k hk
    have h := ha k (Nat.le_of_lt_succ (mem_range.mp hk))
    positivity
  · obtain ⟨k,hk,h⟩ := hp
    have hc := Nat.choose_pos hk
    exact ⟨k,mem_range.mpr (by omega),by positivity⟩

theorem bin_splits (hn : 2 ≤ n) (ha : ∀ k ≤ n, 0 ≤ a k) (hs : (bin n a).Splits)
    (ht : (∃ j : ℕ, t = (j:ℝ)) ∨ (n:ℝ)-2 ≤ t) : (bin n (power a t)).Splits := by
  by_cases h : ∃ k ≤ n, 0 < a k
  · have hw := transform_splits hn (bin_admissible ha hs h) ht
    rwa [transform_bin] at hw
  push Not at h
  have he : bin n (power a t) = bin n (fun _ => (0:ℝ)^t) :=
    bin_congr _ (fun k hk => by rw [power,le_antisymm (h k hk) (ha k hk)])
  rw [he,bin_const]
  exact Splits.mul (Splits.C _) ((Splits.of_natDegree_le_one (by compute_degree)).pow _)

end FreePower
