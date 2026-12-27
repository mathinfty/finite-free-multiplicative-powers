import ClosedCone

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace FreePower

/-!
# Density without labeling roots

Induction for closed predicates on finite coefficient lists. A constant
factor accounts for each missing degree. Perturbing a single linear
factor avoids finitely many roots, even if the original factors coincide.
-/

open Filter Topology Set

def Nice (n : ℕ) (P : ℝ[X]) :=
  P.natDegree ≤ n ∧ (∀ k ≤ n, 0 < P.coeff k) ∧ Simple P

def Admissible (n : ℕ) (P : ℝ[X]) :=
  P.natDegree ≤ n ∧ P.Splits ∧ ∀ x : ℝ, 0 < x → 0 < P.eval x

def ClosedRule (T : ℝ[X] → Prop) :=
  ∀ q : ℝ → ℝ[X], (∀ k, ContinuousAt (fun s => (q s).coeff k) 0) →
    (∀ᶠ s in 𝓝[>] (0:ℝ), T (q s)) → T (q 0)

def lin (u v : ℝ) : ℝ[X] := C v * X + C u

variable {n : ℕ} {P : ℝ[X]} {u v : ℝ}

lemma lin_zero (u v : ℝ) (P : ℝ[X]) : (lin u v * P).coeff 0 = u * P.coeff 0 := by
  simp [lin]

lemma lin_succ (u v : ℝ) (P : ℝ[X]) (k : ℕ) :
    (lin u v * P).coeff (k+1) = v * P.coeff k + u * P.coeff (k+1) := by
  rw [lin,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_mul,coeff_C_mul]

lemma Nice.ne (hp : Nice n P) : P ≠ 0 := by
  intro h
  have h0 := hp.2.1 n le_rfl
  simp [h] at h0

lemma Nice.extend (hp : Nice n P) (hu : 0 < u) (hv : 0 < v)
    (he : ∀ r ∈ P.roots, v*r+u ≠ 0) : Nice (n+1) (lin u v * P) := by
  have hd : (lin u v).natDegree ≤ 1 := by unfold lin; compute_degree
  have hn : lin u v * P ≠ 0 := by
    intro h
    have h0 := lin_zero u v P
    rw [h,coeff_zero] at h0
    exact (mul_pos hu (hp.2.1 _ (Nat.zero_le _))).ne h0
  refine ⟨natDegree_mul_le.trans (by have := hp.1; omega),?_,(Splits.of_natDegree_le_one hd).mul hp.2.2.1,?_⟩
  · intro k hk
    cases k with
    | zero =>
      rw [lin_zero]
      exact mul_pos hu (hp.2.1 _ (Nat.zero_le _))
    | succ k =>
      rw [lin_succ]
      refine add_pos_of_pos_of_nonneg (mul_pos hv (hp.2.1 _ (by omega)))
        (mul_nonneg hu.le ?_)
      by_cases h : k+1 ≤ n
      · exact (hp.2.1 _ h).le
      · rw [coeff_eq_zero_of_natDegree_lt (hp.1.trans_lt (not_le.mp h))]
  · rw [roots_mul hn,lin,roots_C_mul_X_add_C _ hv.ne', Multiset.singleton_add,
      Multiset.nodup_cons]
    refine ⟨fun h => he _ h ?_,hp.2.2.2⟩
    rw [mul_neg,mul_inv_cancel_left₀ hv.ne',neg_add_cancel]

lemma eventually_distinct (u v r : ℝ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), (v+s^2)*r+(u+s) ≠ 0 := by
  by_cases he : v*r+u = 0
  · have hc : ContinuousAt (fun s => 1+s*r) (0:ℝ) :=
      continuousAt_const.add (continuousAt_id.mul continuousAt_const)
    have hn := (hc.eventually_ne (y:=0) (by simp)).filter_mono
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    filter_upwards [self_mem_nhdsWithin,hn] with s hs h
    rw [show (v+s^2)*r+(u+s) = s*(1+s*r) by linear_combination he]
    exact mul_ne_zero (show 0 < s from hs).ne' h
  · have hc : ContinuousAt (fun s => (v+s^2)*r+(u+s)) (0:ℝ) :=
      ((continuousAt_const.add (continuousAt_id.pow 2)).mul continuousAt_const).add
        (continuousAt_const.add continuousAt_id)
    exact (hc.eventually_ne (by simpa using he)).filter_mono nhdsWithin_le_nhds

lemma lin_continuous {q : ℝ → ℝ[X]} {f g : ℝ → ℝ}
    (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
    (hq : ∀ k, ContinuousAt (fun s => (q s).coeff k) 0) (k : ℕ) :
    ContinuousAt (fun s => (lin (f s) (g s) * q s).coeff k) 0 := by
  cases k with
  | zero =>
    simp only [lin_zero]
    exact hf.mul (hq _)
  | succ k =>
    simp only [lin_succ]
    exact (hg.mul (hq _)).add (hf.mul (hq _))

lemma Admissible.peel (hp : Admissible (n+1) P) :
    ∃ (u v : ℝ) (Q : ℝ[X]), 0 ≤ u ∧ 0 ≤ v ∧ P = lin u v * Q ∧ Admissible n Q := by
  by_cases hd : P.natDegree ≤ n
  · exact ⟨1,0,P,zero_le_one,le_rfl,by simp [lin],hd,hp.2⟩
  have hs := hp.2.1
  have hn : P ≠ 0 := by intro h; simp [h] at hd
  obtain ⟨r,hr⟩ := hs.exists_eval_eq_zero (by
    simpa using degree_ne_of_natDegree_ne (p:=P) (show P.natDegree ≠ 0 by omega))
  have hnr : r ≤ 0 := le_of_not_gt fun h => (hp.2.2 r h).ne' hr
  obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr (show P.IsRoot r from hr)
  have hdq := hp.1
  have hq : Q ≠ 0 := by intro h; simp [hQ,h] at hn
  rw [hQ,natDegree_mul (X_sub_C_ne_zero r) hq,natDegree_X_sub_C] at hdq
  refine ⟨-r,1,Q,neg_nonneg.mpr hnr,zero_le_one,by simpa [lin,sub_eq_add_neg] using hQ,
    by omega, hs.of_dvd hn (by rw [hQ]; exact dvd_mul_left _ _),?_⟩
  intro x hx
  have hv := hp.2.2 x hx
  rw [hQ,eval_mul,eval_sub,eval_X,eval_C] at hv
  exact pos_of_mul_pos_right hv (sub_nonneg.mpr (hnr.trans hx.le))

variable {T : ℝ[X] → Prop}

lemma ClosedRule.factor (hc : ClosedRule T) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : ∀ Q, Nice (n+1) Q → T Q) (hp : Nice n P) : T (lin u v * P) := by
  let q := fun s : ℝ => lin (u+s) (v+s^2) * P
  have he : q 0 = lin u v * P := by simp [q]
  rw [← he]
  apply hc q
  · exact lin_continuous (q:=fun _ => P) (f:=fun s => u+s) (g:=fun s => v+s^2)
      (continuousAt_const.add continuousAt_id)
      (continuousAt_const.add (continuousAt_id.pow 2)) (fun _ => continuousAt_const)
  · have hd : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ r ∈ P.roots.toFinset,
        (v+s^2)*r+(u+s) ≠ 0 :=
      (eventually_all_finset _).mpr (fun r _ => eventually_distinct u v r)
    filter_upwards [self_mem_nhdsWithin,hd] with s hs h
    change 0 < s at hs
    exact ha _ (hp.extend (by positivity) (by positivity)
      (fun r hr => h r (Multiset.mem_toFinset.mpr hr)))

theorem ClosedRule.extend (hc : ClosedRule T) (ha : ∀ Q, Nice n Q → T Q)
    (hp : Admissible n P) : T P := by
  induction n generalizing T P with
  | zero =>
    obtain ⟨r,rfl⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero hp.1)
    have hr := hp.2.2 1 zero_lt_one
    rw [eval_C] at hr
    refine ha _ ⟨hp.1,?_,hp.2.1,by simp⟩
    intro k hk
    simpa [Nat.eq_zero_of_le_zero hk] using hr
  | succ n ih =>
    obtain ⟨u,v,Q,hu,hv,he,hq⟩ := hp.peel
    rw [he]
    apply ih (T:=fun R => T (lin u v * R)) _ (fun _ => hc.factor hu hv ha) hq
    intro f hf h
    exact hc (fun s => lin u v * f s)
      (lin_continuous (f:=fun _ => u) (g:=fun _ => v) continuousAt_const continuousAt_const hf) h

end FreePower
