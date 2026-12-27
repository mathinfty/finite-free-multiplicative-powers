import Schur

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace FreePower

/-! # A strict sign test at the poles of the composition ratio -/

open Filter Topology
open Complex (I)

variable {P Q : ℝ[X]} {x : ℝ}

/-- The closed-half-plane hypothesis rules out cancellations on the boundary. -/
theorem residue_neg
    (h : ∀ v : ℂ, 0 < v.im → Stable true (cx P + C v * cx Q))
    (hs : Q.Splits) (hn : Q ≠ 0) (hx : Q.eval x = 0) (hd : Q.derivative.eval x ≠ 0) :
    P.eval x * Q.derivative.eval x < 0 := by
  have hp : P.eval x ≠ 0 := by
    intro he
    apply h I (by simp) x (by simp)
    rw [eval_add,eval_mul,cx_real,cx_real,he,hx]
    simp
  obtain ⟨T,ht⟩ := dvd_iff_isRoot.mpr (show Q.IsRoot x from hx)
  have ht' : Q.derivative.eval x = T.eval x := by
    rw [ht,derivative_mul]
    simp
  let point := fun y : ℝ => (x:ℂ) + (y:ℂ)*I
  have hc : Continuous point := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  let F := fun y => (cx P).eval (point y) / (cx T).eval (point y)
  have h0 : point 0 = x := by simp [point]
  have hT : (cx T).eval (point 0) ≠ 0 := by
    rwa [h0,cx_real,Ne,Complex.ofReal_eq_zero,← ht']
  have hF : ContinuousAt F 0 :=
    ((cx P).continuous.comp hc).continuousAt.div ((cx T).continuous.comp hc).continuousAt hT
  have hlim : (F 0).re ≤ 0 := by
    apply le_of_tendsto ((Complex.continuous_re.continuousAt.comp hF).tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ))))
    filter_upwards [self_mem_nhdsWithin] with y hy
    change 0 < y at hy
    change (F y).re ≤ 0
    by_contra! hpos
    have hpy : 0 < (point y).im := by simpa [point] using hy
    have hv : 0 < (I*F y/(y:ℂ)).im := by
      rw [Complex.div_ofReal_im,Complex.I_mul_im]
      exact div_pos hpos hy
    have hq := stable_cx hs hn (point y) (upper_open.mpr hpy)
    have he : (cx Q).eval (point y) = (y:ℂ)*I*(cx T).eval (point y) := by
      rw [ht,cx,Polynomial.map_mul,Polynomial.map_sub,map_X,map_C,eval_mul,
        eval_sub,eval_X,eval_C]
      change ((x:ℂ)+↑y*I-(x:ℂ)) * _ = _
      rw [add_sub_cancel_left]
      rfl
    rw [he] at hq
    have htn := right_ne_zero_of_mul hq
    apply h _ hv (point y) (upper_closed.mpr hpy.le)
    rw [eval_add,eval_mul,eval_C,he]
    have hyn := Complex.ofReal_ne_zero.mpr hy.ne'
    unfold F
    field_simp
    linear_combination (cx P).eval (point y) * Complex.I_mul_I
  have he : F 0 = ↑(P.eval x / Q.derivative.eval x) := by
    unfold F
    rw [h0,cx_real,cx_real,← ht',Complex.ofReal_div]
  rw [he,Complex.ofReal_re] at hlim
  exact lt_of_le_of_ne (by
    have hprod := mul_nonpos_of_nonpos_of_nonneg hlim (sq_nonneg (Q.derivative.eval x))
    rw [div_mul_eq_mul_div, sq,← mul_assoc,mul_div_cancel_right₀ _ hd] at hprod
    exact hprod) (mul_ne_zero hp hd)

def mixPow (a : ℕ → ℝ) (t : ℝ) (k : ℕ) := a k * (tail a k) ^ (t-1)

def slope (m : ℕ) (a : ℕ → ℝ) (t : ℝ) := bin m (power (tail a) t)

variable {m : ℕ} {a : ℕ → ℝ} {t : ℝ}

lemma power_succ (h : Positive m a) (t : ℝ) {k : ℕ} (hk : k ≤ m) :
    power a t k = a k * power a (t-1) k := by
  rw [power,power]
  rw [show a k * a k ^ (t-1) = a k ^ (1:ℝ) * a k ^ (t-1) by rw [Real.rpow_one],
    ← Real.rpow_add (h k hk),add_sub_cancel]

theorem composed_pencil (ha : Good (m+1) a)
    (hb : (bin m (power (tail a) (t-1))).Splits)
    {v : ℂ} (hv : 0 < v.im) :
    Stable true (cx (bin m (mixPow a t)) + C v * cx (slope m a t)) := by
  have hu := split_strict ha hv
  rw [cx_bin,cx_bin] at hu
  have hu' : Stable true (bin m (fun k => 1 * liftSeq a k + v * liftSeq (tail a) k)) := by
    rw [bin_mix,map_one,one_mul]
    exact hu
  have hc := compose hu' (ha.1.tail.pow (t-1)) hb
  have he : bin m (fun k => (1 * liftSeq a k + v * liftSeq (tail a) k) *
        ↑(power (tail a) (t-1) k)) =
      bin m (fun k => 1 * liftSeq (mixPow a t) k + v * liftSeq (power (tail a) t) k) := by
    apply bin_congr
    intro k hk
    unfold liftSeq mixPow
    rw [power_succ ha.1.tail t hk,Complex.ofReal_mul,Complex.ofReal_mul]
    unfold power
    ring
  rw [he,bin_mix,map_one,one_mul] at hc
  rwa [cx_bin,slope,cx_bin]

theorem slope_residue (ha : Good (m+1) a)
    (hb : (bin m (power (tail a) (t-1))).Splits)
    (hg : Good m (power (tail a) t)) (hx : (slope m a t).eval x = 0) :
    (bin m (mixPow a t)).eval x * (slope m a t).derivative.eval x < 0 :=
  residue_neg (fun _ hv => composed_pencil ha hb hv) hg.2.1 (bin_ne hg.1.top) hx
    (hg.2.regular (bin_ne hg.1.top) hx)

end FreePower
