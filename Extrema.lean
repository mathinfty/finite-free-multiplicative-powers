import ComplexRoots

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace FreePower

/-!
# Reconstructing simple real zeros from critical values

If P and Q have degree m+1 and m with the same leading term coefficient,
the polynomial part of P/Q is z plus a real constant. Negative residues
at all zeros of Q force P/Q to map the upper half-plane into itself.
-/

variable {P Q : ℝ[X]} {m : ℕ}

lemma Simple.nodal (hq : Simple Q) :
    cx Q = C (Q.leadingCoeff:ℂ) * Lagrange.nodal Q.roots.toFinset (fun x => (x:ℂ)) := by
  classical
  change cx Q = C (Q.leadingCoeff:ℂ) * ∏ x ∈ Q.roots.toFinset, (X - C (x:ℂ))
  have he := (hq.1.map Complex.ofRealHom).eq_prod_roots
  rw [leadingCoeff_map,hq.1.roots_map,Multiset.map_map] at he
  rw [Finset.prod_eq_multiset_prod,Multiset.toFinset_val,hq.2.dedup]
  exact he

lemma low_degree (hp : P.natDegree = m+1) (hq : Q.natDegree = m)
    (hc : P.leadingCoeff = Q.leadingCoeff) (hn : Q ≠ 0) :
    ∃ u : ℝ, ((X+C (u:ℂ))*cx Q-cx P).degree < (m : WithBot ℕ) := by
  let u := (P.coeff m - (X*Q).coeff m) / Q.leadingCoeff
  have hm : Q.coeff m = Q.leadingCoeff := by rw [← hq,coeff_natDegree]
  have hn' : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hn
  have hd : ((X+C u)*Q-P).degree < (m:WithBot ℕ) := by
    rw [degree_lt_iff_coeff_zero]
    intro k hk
    rw [add_mul,coeff_sub,coeff_add,coeff_C_mul]
    rcases hk.eq_or_lt with he|hlt
    · subst k
      rw [hm,show u*Q.leadingCoeff = _ from div_mul_cancel₀ _ hn']
      ring
    rw [coeff_eq_zero_of_natDegree_lt (hlt.trans_le' hq.le)]
    rcases (show m+1 ≤ k from hlt).eq_or_lt with he|hgt
    · subst k
      rw [coeff_X_mul,hm,← hc,← coeff_natDegree (p:=P),hp]
      ring
    · have hd := (natDegree_mul_le (p:=X) (q:=Q)).trans_lt
        (show (X : ℝ[X]).natDegree + Q.natDegree < k by rw [natDegree_X]; omega)
      rw [coeff_eq_zero_of_natDegree_lt hd,coeff_eq_zero_of_natDegree_lt (hp.trans_lt hgt)]
      ring
  refine ⟨u,?_⟩
  have h := (degree_map_le (p:=((X+C u)*Q-P)) (f:=Complex.ofRealHom)).trans_lt hd
  rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_add,map_X,map_C] at h
  exact h

lemma imaginary_residue {z : ℂ} {u x : ℝ} (hz : 0 < z.im) (hu : 0 < u) :
    ((u:ℂ) * (z-(x:ℂ))⁻¹).im ≤ 0 := by
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.inv_im,
    Complex.sub_im,sub_zero,zero_mul,add_zero]
  exact mul_nonpos_of_nonneg_of_nonpos hu.le
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (Complex.normSq_nonneg _))

theorem splits_of_residues (hp : P.natDegree = m+1) (hq : Q.natDegree = m)
    (hc : P.leadingCoeff = Q.leadingCoeff) (hn : Q ≠ 0) (hs : Simple Q)
    (hr : ∀ x : ℝ, Q.eval x = 0 → P.eval x * Q.derivative.eval x < 0) :
    P.Splits := by
  classical
  apply splits_cx
  intro z hz he
  obtain ⟨u,hu⟩ := low_degree hp hq hc hn
  let s := Q.roots.toFinset
  let v := fun x : ℝ => (x:ℂ)
  let b := (X+C (u:ℂ))*cx Q-cx P
  let l := (Q.leadingCoeff:ℂ)
  have hl : l ≠ 0 := Complex.ofReal_ne_zero.mpr (leadingCoeff_ne_zero.mpr hn)
  have hqz := stable_cx hs.1 hn z hz
  have hx : ∀ x ∈ s, Q.eval x = 0 :=
    fun x h => (mem_roots hn).mp (Multiset.mem_toFinset.mp h)
  have hne : ∀ i ∈ s, z ≠ v i := by
    intro i _ h
    have h0 := upper_open.mp hz
    simp [h,v] at h0
  have hi : b = Lagrange.interpolate s v (fun i => b.eval (v i)) :=
    Lagrange.eq_interpolate (Complex.ofReal_injective.injOn)
      (by rw [show s.card = m from hs.card.trans hq]; exact hu)
  have hz' : z+(u:ℂ) = ∑ i ∈ s,
      l⁻¹ * (Lagrange.nodalWeight s v i * (z-v i)⁻¹ * b.eval (v i)) := by
    apply mul_left_cancel₀ hqz
    calc
      (cx Q).eval z * (z+↑u) = b.eval z := by simp [b,he,mul_comm]
      _ = _ := by
        have h0 := congrArg (Polynomial.eval z) hi
        rw [Lagrange.eval_interpolate_not_at_node _ hne] at h0
        rw [h0,← mul_sum,hs.nodal,eval_mul,eval_C]
        change _ = l * (Lagrange.nodal s v).eval z * _
        rw [mul_assoc, mul_left_comm,mul_inv_cancel_left₀ hl]
  have hle : z.im ≤ 0 := by
    have he' := congrArg Complex.im hz'
    rw [Complex.add_im,Complex.ofReal_im,add_zero, Complex.im_sum] at he'
    rw [he']
    apply sum_nonpos
    intro i hmem
    have hiq := hx i hmem
    have hsgn := hr i hiq
    have hpos : 0 < (Q.derivative.eval i)⁻¹ * (-P.eval i) := by
      rw [inv_mul_eq_div]
      rcases mul_neg_iff.mp hsgn with h|h
      · exact div_pos_of_neg_of_neg (neg_neg_of_pos h.1) h.2
      · exact div_pos (neg_pos.mpr h.1) h.2
    have hw : l⁻¹ * Lagrange.nodalWeight s v i * b.eval (v i) =
        ↑((Q.derivative.eval i)⁻¹ * (-P.eval i)) := by
      have hd : ↑(Q.derivative.eval i) =
          l * (Lagrange.nodal s v).derivative.eval (v i) := by
        rw [← cx_real, cx,← derivative_map, ← show cx Q = Q.map Complex.ofRealHom from rfl]
        rw [hs.nodal,derivative_C_mul,eval_mul,eval_C]
      rw [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_neg,hd,
        Lagrange.nodalWeight_eq_eval_derivative_nodal hmem,mul_inv]
      unfold b v
      rw [eval_sub,eval_mul,cx_real,cx_real,hiq,Complex.ofReal_zero,mul_zero,zero_sub]
    rw [← mul_assoc,← mul_assoc,mul_right_comm,hw]
    exact imaginary_residue (upper_open.mp hz) hpos
  exact (upper_open.mp hz).not_ge hle

lemma bin_lead {n : ℕ} {a : ℕ → ℝ} (ha : Positive n a) : (bin n a).leadingCoeff = a n := by
  rw [← coeff_natDegree,bin_nat ha.top,bin_top]

theorem good_of_extrema {a : ℕ → ℝ} (hp : Positive (m+1) a) (hq : Good m (tail a))
    (he : ∀ x : ℝ, (bin m (tail a)).eval x = 0 →
        (bin (m+1) a).eval x * (bin m (tail a)).derivative.eval x < 0) :
    Good (m+1) a := by
  have hc : (bin (m+1) a).leadingCoeff = (bin m (tail a)).leadingCoeff := by
    rw [bin_lead hp,bin_lead hq.1]
    rfl
  have hs := splits_of_residues (bin_nat hp.top) (bin_nat hq.1.top) hc
    (bin_ne hq.1.top) hq.2 he
  refine ⟨hp,simple_intro hs (bin_ne hp.top) ?_⟩
  intro x hx hd
  rw [bin_derivative,eval_mul,eval_C] at hd
  have hr := he x ((mul_eq_zero.mp hd).resolve_left (by positivity))
  rw [hx,zero_mul] at hr
  exact lt_irrefl _ hr

end FreePower
