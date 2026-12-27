import Motion

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace FreePower

/-!
# A maximum principle for critical values

It suffices to compare values at nearby minima by elementary
one-variable calculus. No differentiable labeling of critical points,
even locally, is part of the hypotheses.
-/

open Set Filter Topology

variable {F G H J : ℝ → ℝ → ℝ} {k s x L : ℝ}

structure PathTest (F G H J : ℝ → ℝ → ℝ) (k L : ℝ) : Prop where
  cf : OnStrip F
  cg : OnStrip G
  ch : OnStrip H
  cj : OnStrip J
  pos : 0 < k
  fx : ∀ s x, HasDerivAt (F s) (k * G s x) x
  gx : ∀ s x, HasDerivAt (G s) (J s x) x
  ft : ∀ s ∈ Ioc (0:ℝ) 1, ∀ x, HasDerivAt (fun r => F r x) (H s x / s) s
  bd : ∀ s ∈ Ioc (0:ℝ) 1, ∀ x, G s x = 0 → x ∈ Icc L 0
  start : ∀ x, G 0 x = 0 → F 0 x = 0
  transverse : ∀ s ∈ Ioc (0:ℝ) 1, ∀ x, G s x = 0 → H s x * J s x < 0

lemma OnStrip.neg (h : OnStrip F) : OnStrip (-F) :=
  fun s hs x => (h s hs x).neg

lemma OnStrip.atTime (h : OnStrip F) (hs : s ∈ Icc (0:ℝ) 1) (x : ℝ) :
    ContinuousAt (fun r => F r x) s :=
  (h s hs x).comp_of_eq (continuousAt_id.prodMk continuousAt_const) rfl

lemma PathTest.neg (h : PathTest F G H J k L) : PathTest (-F) (-G) (-H) (-J) k L where
  cf := h.cf.neg
  cg := h.cg.neg
  ch := h.ch.neg
  cj := h.cj.neg
  pos := h.pos
  fx := fun s x => by simpa using (h.fx s x).neg
  gx := fun s x => (h.gx s x).neg
  ft := fun s hs x => by
    change HasDerivAt _ ((-H s x)/s) _
    rw [neg_div]
    exact (h.ft s hs x).neg
  bd := fun s hs x hx => h.bd s hs x (by simpa using hx)
  start := fun x hx => by simpa using h.start x (by simpa using hx)
  transverse := fun s hs x hx => by simpa using h.transverse s hs x (by simpa using hx)

private lemma window {U : Set ℝ} (hu : U ∈ 𝓝 x) :
    ∃ a b, a < x ∧ x < b ∧ Icc a b ⊆ U := by
  obtain ⟨ε,he,hs⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨x-ε/2,x+ε/2,by linarith,by linarith,?_⟩
  intro y hy
  apply hs
  rw [Metric.mem_ball,Real.dist_eq,abs_lt]
  constructor <;> linarith [hy.1,hy.2]

private lemma increasing {f d : ℝ → ℝ} {a b : ℝ} (h : a < b)
    (hf : ∀ z ∈ Icc a b, HasDerivAt f (d z) z)
    (hd : ∀ z ∈ Ioo a b, 0 < d z) : f a < f b := by
  have hc : ContinuousOn f (Icc a b) :=
    fun z hz => (hf z hz).continuousAt.continuousWithinAt
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f d h hc
    (fun y hy => hf y (Ioo_subset_Icc_self hy))
  exact sub_pos.mp (by
    have hp := hd z hz
    rw [he] at hp
    simpa using (lt_div_iff₀ (sub_pos.mpr h)).mp hp)

private lemma decreasing {f d : ℝ → ℝ} {a b : ℝ} (h : a < b)
    (hf : ∀ z ∈ Icc a b, HasDerivAt f (d z) z)
    (hd : ∀ z ∈ Ioo a b, d z < 0) : f b < f a :=
  neg_lt_neg_iff.mp (increasing (f:=-f) (d:=-d) h (fun z hz => (hf z hz).neg)
    (fun z hz => neg_pos.mpr (hd z hz)))

private lemma PathTest.local_min (h : PathTest F G H J k L)
    {a b : ℝ} (hx : x ∈ Icc a b) (he : G s x = 0)
    (hm : StrictMonoOn (G s) (Icc a b)) {y} (hy : y ∈ Icc a b) :
    F s x ≤ F s y := by
  have hd := fun z => h.fx s z
  rcases lt_trichotomy y x with hlt|rfl|hgt
  · refine (decreasing (d:=fun z => k*G s z) hlt (fun z _ => hd z) ?_).le
    intro z hz
    have hz' : z ∈ Icc a b := ⟨hy.1.trans hz.1.le,hz.2.le.trans hx.2⟩
    exact mul_neg_of_pos_of_neg h.pos ((hm hz' hx hz.2).trans_eq he)
  · exact le_rfl
  · refine (increasing (d:=fun z => k*G s z) hgt (fun z _ => hd z) ?_).le
    intro z hz
    have hz' : z ∈ Icc a b := ⟨hx.1.trans hz.1.le,hz.2.le.trans hy.2⟩
    exact mul_pos h.pos (he.symm.trans_lt (hm hx hz' hz.1))

lemma PathTest.improve (h : PathTest F G H J k L) (hs : s ∈ Ioc (0:ℝ) 1)
    (he : G s x = 0) (hj : 0 < J s x) :
    ∃ u ∈ Ioc (0:ℝ) 1, ∃ y, G u y = 0 ∧ 0 < J u y ∧ F s x < F u y := by
  have hs' := Ioc_subset_Icc_self hs
  have hh := neg_of_mul_neg_left (h.transverse s hs x he) hj.le
  have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (s,x), H p.1 p.2 < 0 ∧ 0 < J p.1 p.2 :=
    ((h.ch s hs' x).eventually_lt continuousAt_const hh).and
      (continuousAt_const.eventually_lt (h.cj s hs' x) hj)
  obtain ⟨U,hU,V,hV,hrect⟩ := mem_nhds_prod_iff.mp hev
  obtain ⟨a,b,ha,hb,hab⟩ := window hV
  have hax : x ∈ Icc a b := ⟨ha.le,hb.le⟩
  have hr : ∀ r ∈ U, ∀ z ∈ Icc a b, H r z < 0 ∧ 0 < J r z :=
    fun r hr z hz => hrect (show (r,z) ∈ U ×ˢ V from ⟨hr,hab hz⟩)
  have hm : StrictMonoOn (G s) (Icc a b) := by
    intro y hy z hz hyz
    refine increasing (d:=J s) hyz (fun w _ => h.gx s _) ?_
    exact fun w hw => (hr s (mem_of_mem_nhds hU) w
      ⟨hy.1.trans hw.1.le,hw.2.le.trans hz.2⟩).2
  have hl : G s a < 0 := (hm (left_mem_Icc.mpr (ha.trans hb).le) hax ha).trans_eq he
  have ht : 0 < G s b := he.symm.trans_lt (hm hax (right_mem_Icc.mpr (ha.trans hb).le) hb)
  have htime : ∀ᶠ r in 𝓝 s, 0 < r ∧ r ∈ U ∧ G r a < 0 ∧ 0 < G r b := by
    filter_upwards [Ioi_mem_nhds hs.1,hU,
      (h.cg.atTime hs' a).eventually_lt continuousAt_const hl,
      continuousAt_const.eventually_lt (h.cg.atTime hs' b) ht] with r h1 h2 h3 h4
    exact ⟨h1,h2,h3,h4⟩
  obtain ⟨u,v,hu,hv,hwin⟩ := window htime
  have h0 : 0 < u ∧ u ∈ U ∧ G u a < 0 ∧ 0 < G u b :=
    hwin (left_mem_Icc.mpr (hu.trans hv).le)
  have hcont : ContinuousOn (G u) (Icc a b) :=
    fun y _ => (h.gx u y).continuousAt.continuousWithinAt
  obtain ⟨y,hy,hgy⟩ := intermediate_value_Icc (ha.trans hb).le hcont
    (show 0 ∈ Icc (G u a) (G u b) from ⟨h0.2.2.1.le,h0.2.2.2.le⟩)
  refine ⟨u,⟨h0.1,hu.le.trans hs.2⟩,y,hgy,(hr u h0.2.1 y hy).2,
    (h.local_min hax he hm hy).trans_lt ?_⟩
  refine decreasing (d:=fun r => H r y / r) hu
    (fun r h' => h.ft r ⟨h0.1.trans_le h'.1,h'.2.trans hs.2⟩ y) ?_
  intro r hr'
  have hru : r ∈ U := (hwin (show r ∈ Icc u v from
    ⟨hr'.1.le,(hr'.2.trans hv).le⟩)).2.1
  exact div_neg_of_neg_of_pos (hr r hru y hy).1 (h0.1.trans hr'.1)

theorem PathTest.negative (h : PathTest F G H J k L) (hs : s ∈ Ioc (0:ℝ) 1)
    (he : G s x = 0) (hj : 0 < J s x) : F s x < 0 := by
  by_contra! hbad
  have hpos : ∃ u ∈ Ioc (0:ℝ) 1, ∃ y, G u y = 0 ∧ 0 < J u y ∧ 0 < F u y := by
    obtain ⟨u,hu,y,he',hj',hf⟩ := h.improve hs he hj
    exact ⟨u,hu,y,he',hj',hbad.trans_lt hf⟩
  let B := Icc (0:ℝ) 1 ×ˢ Icc L 0
  let K := B ∩ (Function.uncurry G) ⁻¹' {0}
  let D := K ∩ (Function.uncurry J) ⁻¹' Ici 0
  have hb : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hg : ContinuousOn (Function.uncurry G) B :=
    fun p hp => (h.cg _ hp.1 _).continuousWithinAt
  have hk : IsClosed K := hg.preimage_isClosed_of_isClosed hb.isClosed isClosed_singleton
  have hc : ContinuousOn (Function.uncurry J) K :=
    fun p hp => (h.cj _ hp.1.1 _).continuousWithinAt
  have hd : IsCompact D := hb.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed hk isClosed_Ici) (fun _ hp => hp.1.1)
  have hf : ContinuousOn (Function.uncurry F) D :=
    fun p hp => (h.cf _ hp.1.1.1 _).continuousWithinAt
  have hmem : ∀ r ∈ Ioc (0:ℝ) 1, ∀ z, G r z = 0 → 0 < J r z → (r,z) ∈ D :=
    fun r hr z hg' hj' => ⟨⟨⟨Ioc_subset_Icc_self hr,h.bd r hr z hg'⟩,hg'⟩,hj'.le⟩
  obtain ⟨u,hu,y,he',hj',hf'⟩ := hpos
  have hy := hmem _ hu _ he' hj'
  obtain ⟨⟨r,z⟩,hm,hmax⟩ := hd.exists_isMaxOn ⟨_,hy⟩ hf
  have hfp : 0 < F r z := hf'.trans_le (hmax hy)
  have hgr : G r z = 0 := hm.1.2
  have hr : r ∈ Ioc (0:ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hm.1.1.1.1 ?_,hm.1.1.1.2⟩
    intro heq
    subst r
    exact hfp.ne' (h.start _ hgr)
  have hjr : 0 < J r z := by
    refine lt_of_le_of_ne hm.2 ?_
    intro heq
    have hlt := h.transverse _ hr z hgr
    rw [← heq,mul_zero] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨v,hv,w,hgw,hjw,hw⟩ := h.improve hr hgr hjr
  exact hw.not_ge (hmax (hmem v hv w hgw hjw))

theorem PathTest.sign (h : PathTest F G H J k L) (hs : s ∈ Ioc (0:ℝ) 1)
    (he : G s x = 0) : F s x * J s x < 0 := by
  rcases lt_trichotomy (J s x) 0 with hj|hj|hj
  · have hn : -F s x < 0 := h.neg.negative hs (by simp [he]) (neg_pos.mpr hj)
    exact mul_neg_of_pos_of_neg (neg_neg_iff_pos.mp hn) hj
  · have hm := h.transverse s hs x he
    rw [hj,mul_zero] at hm
    exact False.elim (lt_irrefl _ hm)
  · exact mul_neg_of_neg_of_pos (h.negative hs he hj) hj

end FreePower
