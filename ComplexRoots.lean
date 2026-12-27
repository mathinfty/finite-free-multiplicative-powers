import BinomialBasis

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace FreePower

/-! # Real-rootedness and the two half-planes -/

open scoped ComplexConjugate

def Upper (closed : Bool) (z : ℂ) := if closed then 0 ≤ z.im else 0 < z.im

def Stable (closed : Bool) (p : ℂ[X]) := ∀ z : ℂ, Upper closed z → p.eval z ≠ 0

def cx (p : ℝ[X]) : ℂ[X] := p.map Complex.ofRealHom

def liftSeq (a : ℕ → ℝ) (k : ℕ) : ℂ := a k

variable {p : ℝ[X]} {c : Bool} {z : ℂ}

@[simp] lemma upper_open : Upper false z ↔ 0 < z.im := by simp [Upper]

@[simp] lemma upper_closed : Upper true z ↔ 0 ≤ z.im := by simp [Upper]

lemma Upper.nonneg (h : Upper c z) : 0 ≤ z.im := by
  cases c
  · exact (upper_open.mp h).le
  · exact upper_closed.mp h

lemma Upper.rescale (h : Upper c z) {r : ℝ} (hr : 0 < r) :
    Upper c (z/r) := by
  cases c
  · rw [upper_open,Complex.div_ofReal_im]
    exact div_pos (upper_open.mp h) hr
  · rw [upper_closed,Complex.div_ofReal_im]
    exact div_nonneg (upper_closed.mp h) hr.le

lemma cx_bin (n : ℕ) (a : ℕ → ℝ) : cx (bin n a) = bin n (liftSeq a) := by
  rw [cx,bin_map]
  rfl

lemma cx_real (p : ℝ[X]) (x : ℝ) : (cx p).eval (x : ℂ) = ↑(p.eval x) := by
  exact eval_map_apply Complex.ofRealHom x

lemma cx_conj (p : ℝ[X]) (w : ℂ) : (cx p).eval (conj w) = conj ((cx p).eval w) := by
  rw [cx,eval_map,eval_map]
  change aeval (conj w) p = conj (aeval w p)
  rw [aeval_conj]

lemma cx_ne (h : p ≠ 0) : cx p ≠ 0 :=
  map_ne_zero h

lemma stable_cx (hp : p.Splits) (hn : p ≠ 0) : Stable false (cx p) := by
  intro w hw he
  have h := (mem_roots (cx_ne hn)).mpr he
  rw [cx,hp.roots_map,Multiset.mem_map] at h
  obtain ⟨r,_,rfl⟩ := h
  simp at hw

lemma splits_cx (h : Stable false (cx p)) : p.Splits := by
  apply Splits.of_splits_map Complex.ofRealHom (IsAlgClosed.splits _)
  intro w hw
  have he : (cx p).eval w = 0 := isRoot_of_mem_roots hw
  have hi : w.im = 0 := by
    rcases lt_trichotomy w.im 0 with hl | heq | hg
    · exact False.elim (h (conj w) (by simp [hl]) (by rw [cx_conj,he,map_zero]))
    · exact heq
    · exact False.elim (h w (upper_open.mpr hg) he)
  exact ⟨w.re,Complex.ext rfl hi.symm⟩

lemma stable_rescale {q : ℂ[X]} (hp : Stable c q) {d : ℂ} (hd : d ≠ 0) :
    Stable c (C d * q) := by
  intro w hw
  rw [eval_mul,eval_C]
  exact mul_ne_zero hd (hp w hw)

end FreePower
