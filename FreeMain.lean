import Multiplier
import Statements

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace FreePower

/-!
# Sharp exponents for normalized multiplicative powers

The implication from the exponent condition includes zero coefficients.
Necessity already holds for inputs of full degree with constant term one,
tested on the single normalized sequence aₖ=1+k.
-/

open BinomialPowers

variable {n : ℕ} {t : ℝ}

def spike (b : ℝ) (k : ℕ) : ℝ := b+k

lemma spike_link (n : ℕ) (b t : ℝ) :
    bin n (power (spike b) t) = (-1)^n * (P n b t).comp (-X) := by
  induction n generalizing b with
  | zero => simp [bin,P,alt,spike,power]
  | succ n ih =>
    have he : tail (power (spike b) t) = power (spike (b+1)) t := by
      funext k
      simp only [tail,power,spike,Nat.cast_succ]
      rw [show b + ((k:ℝ)+1) = b+1+k by ring]
    rw [bin,he,ih,ih,P_rec,sub_comp,mul_comp,X_comp,pow_succ]
    ring

theorem spike_iff (hn : 2 ≤ n) (t : ℝ) :
    (bin n (power (spike 1) t)).Splits ↔
      (∃ j : ℕ, t = (j:ℝ)) ∨ (n:ℝ)-2 ≤ t := by
  rw [spike_link,← schubr_iff hn (b:=1) (by norm_num) (Or.inl zero_lt_one)]
  have h : ((-1:ℝ[X])^n).Splits := (Splits.one.neg).pow _
  constructor
  · intro hp
    have he := (h.mul hp).comp_neg_X
    rw [← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul,comp_assoc,neg_comp,
      X_comp,neg_neg,comp_X] at he
    exact he
  · exact fun hp => h.mul hp.comp_neg_X

lemma spike_splits (hn : 2 ≤ n) : (bin n (spike 1)).Splits := by
  have he : power (spike 1) 1 = spike 1 := by funext k; simp [power]
  rw [← he]
  exact (spike_iff hn 1).mpr (Or.inl ⟨1,by simp⟩)

theorem positive_exponents (hn : 2 ≤ n) (t : ℝ) :
    (∀ a : ℕ → ℝ, a 0 = 1 → Positive n a → (bin n a).Splits →
      (bin n (power a t)).Splits) ↔
    (∃ j : ℕ, t = (j:ℝ)) ∨ (n:ℝ)-2 ≤ t := by
  constructor
  · intro h
    exact (spike_iff hn t).mp (h _ (by simp [spike]) (fun k _ => by unfold spike; positivity)
      (spike_splits hn))
  · exact fun ht _ _ hp hs => bin_splits hn (fun k hk => (hp k hk).le) hs ht

theorem universal_exponents (hn : 2 ≤ n) (t : ℝ) :
    (∀ a : ℕ → ℝ, (∀ k ≤ n, 0 ≤ a k) → (bin n a).Splits →
      (bin n (power a t)).Splits) ↔
    (∃ j : ℕ, t = (j:ℝ)) ∨ (n:ℝ)-2 ≤ t := by
  constructor
  · intro h
    exact (positive_exponents hn t).mp (fun a _ ha => h a (fun k hk => (ha k hk).le))
  · exact fun ht _ hp hs => bin_splits hn hp hs ht

/-- Statement in ordinary polynomial notation, with no auxiliary predicates. -/
theorem critical_exponent (hn : 2 ≤ n) (t : ℝ) :
    (∀ a : ℕ → ℝ, (∀ k ≤ n, 0 ≤ a k) →
        (∑ k ∈ range (n+1), C ((n.choose k:ℝ)*a k) * X^k).Splits →
        (∑ k ∈ range (n+1), C ((n.choose k:ℝ)*(a k)^t) * X^k).Splits) ↔
      (∃ j : ℕ, t = (j:ℝ)) ∨ (n:ℝ)-2 ≤ t := by
  simpa only [bin_sum,power] using universal_exponents hn t

#print axioms FreePower.critical_exponent
#print axioms FreePower.strict_power
#print axioms FreePower.positive_exponents
#print axioms FreePower.universal_exponents

end FreePower
