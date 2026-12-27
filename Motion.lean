import Deform
import Residue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace FreePower

/-! # Differential identities for the path of powered polynomials -/

def value (n : ℕ) (a : ℕ → ℝ) (t s x : ℝ) :=
  (bin n (power (flow s a) t)).eval x

def critical (m : ℕ) (a : ℕ → ℝ) (t s x : ℝ) :=
  (slope m (flow s a) t).eval x

def curvature (m : ℕ) (a : ℕ → ℝ) (t s x : ℝ) :=
  (slope m (flow s a) t).derivative.eval x

def speed (m : ℕ) (a : ℕ → ℝ) (t s x : ℝ) :=
  ((m:ℝ)+1) * t * x *
    (critical m a t s x - (bin m (mixPow (flow s a) t)).eval x)

private def delta (b : ℕ → ℝ) (t : ℝ) (k : ℕ) :=
  (k:ℝ) * (power b t k - b (k-1) * b k ^ (t-1))

variable {n m : ℕ} {a : ℕ → ℝ} {t s x : ℝ}

private lemma change_power (hs : s ∈ Set.Ioc (0:ℝ) 1) (ha : Positive n a)
    (t : ℝ) {k : ℕ} (hk : k ≤ n) :
    HasDerivAt (fun u => power (flow u a) t k) ((t/s)*delta (flow s a) t k) s := by
  obtain ⟨d,hd,hde⟩ := flow_deriv a k s
  have hp := flow_positive (Set.Ioc_subset_Icc_self hs) ha
  have he := hd.rpow_const (p:=t) (Or.inl (hp _ hk).ne')
  apply he.congr_deriv
  rw [delta,power_succ hp t hk]
  unfold power
  have hn := hs.1
  field_simp
  linear_combination t * hde * (flow s a k ^ (t-1))

private lemma delta_sum (m : ℕ) (b : ℕ → ℝ) (t x : ℝ) :
    (bin (m+1) (delta b t)).eval x = ((m:ℝ)+1)*x*
      ((slope m b t).eval x - (bin m (mixPow b t)).eval x) := by
  rw [bin_apply,sum_range_succ',slope,bin_apply,bin_apply,
    show delta b t 0 = 0 by simp [delta],mul_zero,zero_mul,add_zero,
    ← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  dsimp only [delta,mixPow,power,tail]
  rw [Nat.succ_sub_one,pow_succ]
  have hb : ((m:ℝ)+1)*m.choose k =
      ((m+1).choose (k+1):ℝ)*((k:ℝ)+1) := by exact_mod_cast Nat.add_one_mul_choose_eq m k
  rw [Nat.cast_succ]
  linear_combination -x*x^k*(b (k+1)^t-b k*b (k+1)^(t-1))*hb

lemma value_time (hs : s ∈ Set.Ioc (0:ℝ) 1) (ha : Positive (m+1) a)
    (t x : ℝ) :
    HasDerivAt (fun u => value (m+1) a t u x) (speed m a t s x/s) s := by
  unfold value
  simp_rw [bin_apply]
  have he : speed m a t s x/s =
      (t/s) * (bin (m+1) (delta (flow s a) t)).eval x := by
    rw [delta_sum,speed,critical]
    ring
  rw [he,bin_apply,mul_sum]
  apply HasDerivAt.fun_sum
  intro k hk
  have hc := change_power hs ha t (Nat.le_of_lt_succ (mem_range.mp hk))
  apply ((hc.const_mul _).mul_const _).congr_deriv
  ring

lemma value_space (m : ℕ) (a : ℕ → ℝ) (t s x : ℝ) :
    HasDerivAt (value (m+1) a t s) (((m:ℝ)+1)*critical m a t s x) x := by
  have he := (bin (m+1) (power (flow s a) t)).hasDerivAt x
  rw [bin_derivative,eval_mul,eval_C] at he
  exact he

lemma critical_space (m : ℕ) (a : ℕ → ℝ) (t s x : ℝ) :
    HasDerivAt (critical m a t s) (curvature m a t s x) x :=
  Polynomial.hasDerivAt _ _

def OnStrip (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ x : ℝ, ContinuousAt (Function.uncurry F) (s,x)

lemma continuous_bin {b : ℝ → ℕ → ℝ} (x : ℝ)
    (h : ∀ k ≤ n, ContinuousAt (fun r => b r k) s) :
    ContinuousAt (fun p : ℝ × ℝ => (bin n (b p.1)).eval p.2) (s,x) := by
  induction n generalizing b with
  | zero =>
    simp only [bin,eval_C]
    exact (h 0 le_rfl).comp (x:=(s,x)) continuous_fst.continuousAt
  | succ k ih =>
    simp only [bin_eval]
    exact (ih (b:=b) (fun j hj => h j (by omega))).add
      (continuous_snd.continuousAt.mul
      (ih (b:=fun r => tail (b r)) (fun j hj => h (j+1) (by omega))))

lemma continuous_power (t : ℝ) (k : ℕ) (h : 0 < flow s a k) :
    ContinuousAt (fun r => power (flow r a) t k) s :=
  (flow_continuous a k).continuousAt.rpow_const (Or.inl h.ne')

lemma value_continuous (ha : Positive n a) (t : ℝ) : OnStrip (value n a t) := by
  intro s hs x
  exact continuous_bin (b:=fun r => power (flow r a) t) x
    (fun k hk => continuous_power t k (flow_positive hs ha _ hk))

lemma critical_continuous (ha : Positive (m+1) a) (t : ℝ) : OnStrip (critical m a t) := by
  intro s hs x
  exact continuous_bin (b:=fun r => power (tail (flow r a)) t) x
    (fun k hk => continuous_power t (k+1) (flow_positive hs ha _ (by omega)))

lemma curvature_continuous (ha : Positive (m+1) a) (t : ℝ) : OnStrip (curvature m a t) := by
  intro s hs x
  change ContinuousAt (fun p : ℝ × ℝ => curvature m a t p.1 p.2) (s,x)
  cases m with
  | zero =>
    simp only [curvature,slope,bin,derivative_C,eval_zero]
    exact continuousAt_const
  | succ k =>
    simp only [curvature,slope,bin_derivative,eval_mul,eval_C]
    exact continuousAt_const.mul
      (continuous_bin (b:=fun r => tail (power (tail (flow r a)) t)) x
        (fun j hj => continuous_power t (j+1+1) (flow_positive hs ha _ (by omega))))

lemma speed_continuous (ha : Positive (m+1) a) (t : ℝ) : OnStrip (speed m a t) := by
  intro s hs x
  have h : ContinuousAt (fun p : ℝ × ℝ => (bin m (mixPow (flow p.1 a) t)).eval p.2) (s,x) :=
    continuous_bin x (b:=fun r => mixPow (flow r a) t)
      (fun k hk => (flow_continuous _ _).continuousAt.mul
        (continuous_power (t-1) (k+1) (flow_positive hs ha _ (by omega))))
  exact (continuousAt_const.mul continuous_snd.continuousAt).mul
    ((critical_continuous ha t s hs x).sub h)

end FreePower
