import CriticalBound
import TurningPoints

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace FreePower

/-!
# Strict preservation above the critical exponent

The induction needs two powers, t and t−1, of the normalized derivative.
At each step the speed of a critical value has the opposite sign to the
second derivative. The maximum principle then gives the same sign rule
for the value itself.
-/

open Set

variable {m n : ℕ} {a : ℕ → ℝ} {s t x : ℝ}

private lemma speed_sign (ht : 0 < t) (ha : Good (m+1) (flow s a))
    (hu : Good m (power (tail (flow s a)) (t-1)))
    (hv : Good m (power (tail (flow s a)) t))
    (hx : critical m a t s x = 0) :
    speed m a t s x * curvature m a t s x < 0 := by
  have hn := hv.1.root_neg hx
  have hr := slope_residue (x:=x) ha hu.2.1 hv hx
  rw [speed,hx,zero_sub,mul_neg,neg_mul,mul_assoc]
  exact neg_neg_of_pos (mul_pos_of_neg_of_neg
    (mul_neg_of_pos_of_neg (by positivity) hn) hr)

theorem strict_step (hm : 0 < m) (ha : Good (m+1) a) (ht : 0 < t)
    (hu : ∀ s ∈ Ioc (0:ℝ) 1, Good m (power (tail (flow s a)) (t-1)))
    (hv : ∀ s ∈ Ioc (0:ℝ) 1, Good m (power (tail (flow s a)) t)) :
    Good (m+1) (power a t) := by
  obtain ⟨L,hL⟩ := critical_bound hm ha.1 hv
  have hp : PathTest (value (m+1) a t) (critical m a t) (speed m a t)
      (curvature m a t) ((m:ℝ)+1) L :=
    { cf := value_continuous ha.1 t
      cg := critical_continuous ha.1 t
      ch := speed_continuous ha.1 t
      cj := curvature_continuous ha.1 t
      pos := by positivity
      fx := value_space (m:=m) _ _
      gx := critical_space (m:=m) _ _
      ft := fun _ hs x => value_time hs ha.1 t x
      bd := hL
      start := fun _ => start_zero m a t
      transverse := fun s hs x hx =>
        speed_sign ht (flow_good hs ha) (hu s hs) (hv s hs) hx }
  have h1 : (1:ℝ) ∈ Ioc (0:ℝ) 1 := ⟨zero_lt_one,le_rfl⟩
  have h := hv 1 h1
  rw [flow_end] at h
  apply good_of_extrema (ha.1.pow t) h
  intro y hy
  have hsign := hp.sign (x:=y) h1
  rw [critical,value,curvature,flow_end] at hsign
  exact hsign hy

theorem strict_power (hn : 1 ≤ n) (ha : Good n a) (ht : (n:ℝ)-2 < t) :
    Good n (power a t) := by
  induction n generalizing t a with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst m
      exact good_one (ha.1.pow t)
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
    rw [Nat.cast_succ] at ht
    exact strict_step (Nat.pos_of_ne_zero hm) ha (by linarith)
      (fun _ hs => ih (by omega) (flow_good hs ha).tail (by linarith))
      (fun _ hs => ih (by omega) (flow_good hs ha).tail (by linarith))

theorem integer_power (ha : Positive n a) (hs : (bin n a).Splits) (r : ℕ) :
    (bin n (power a (r:ℝ))).Splits := by
  induction r with
  | zero =>
    rw [show power a ((0:ℕ):ℝ) = fun _ => 1 by funext k; simp [power],
      bin_const,map_one,one_mul]
    exact (Splits.of_natDegree_le_one (by compute_degree)).pow _
  | succ r ih =>
    have he : bin n (power a ((r+1:ℕ):ℝ)) =
        bin n (fun k => power a (r:ℝ) k * a k) := by
      apply bin_congr
      intro k hk
      rw [power_succ ha _ hk,Nat.cast_succ,add_sub_cancel_right,mul_comm]
    rw [he]
    exact compose_real ih (bin_ne (ha.pow _).top) ha hs

end FreePower
