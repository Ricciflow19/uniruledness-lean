import Uniruledness.AbelianCover.AnalyticMixedCubicOpenChart

/-!
# Projection of a cubic chart away from its branch locus
-/

namespace Uniruledness.AbelianCover

open Filter Set Topology
open scoped Topology

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

private abbrev V := I → ℂ

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Where every cubic root is nonzero, the base projection is an open
coordinate with a holomorphic inverse in the ambient product. -/
theorem complexCubicSolutionSpace_projection_has_analyticOpenChart
    (d : V (I := I) → ℂ) (s : I → V (I := I) → ℂ)
    (p : complexCubicSolutionSpace d s) (hd : AnalyticAt ℂ d p.val.1)
    (hs : ∀ i, AnalyticAt ℂ (s i) p.val.1) (hRoot : ∀ i, p.val.2 i ≠ 0) :
    ∃ e : OpenPartialHomeomorph (complexCubicSolutionSpace d s) (V (I := I)),
      p ∈ e.source ∧ (e : complexCubicSolutionSpace d s → V (I := I)) = (fun q => q.val.1) ∧
      ∀ v ∈ e.target, AnalyticAt ℂ (fun w => (e.symm w).val) v := by
  classical
  let S := complexCubicSolutionSpace d s
  let a := p.val.1
  let u := p.val.2
  let ρ (i : I) (x : V (I := I)) := s i x / d x
  have hρ (i : I) : AnalyticAt ℂ (ρ i) a := (hs i).div hd p.property.1
  have hExists (i : I) := exists_analyticCubicRoot (hρ i) (hRoot i) (p.property.2 i)
  choose ψ hBase hAnalytic hPower hLocal using hExists
  let decode (x : V (I := I)) := (x, fun i => ψ i x)
  have hDec : decode a = p.val := Prod.ext rfl (funext hBase)
  have hD : AnalyticAt ℂ decode a := analyticAt_id.prod (AnalyticAt.pi hAnalytic)
  have hValid : ∀ᶠ x in 𝓝 a, cubicChartSolution d s (decode x) := by
    filter_upwards [hd.continuousAt.eventually (isOpen_compl_singleton.eventually_mem p.property.1),
      eventually_all.mpr hPower] with x hx hp
    exact ⟨hx, hp⟩
  let g (x : V (I := I)) : S := if h : cubicChartSolution d s (decode x) then ⟨decode x, h⟩ else p
  let f (q : S) := q.val.1
  have hg : g a = p := Subtype.ext (by simp only [g, dif_pos hValid.self_of_nhds, hDec])
  have hGraph : ∀ᶠ q : S in 𝓝 p, q.val.2 = fun i => ψ i q.val.1 := by
    have hNear (i : I) : ∀ᶠ q : S in 𝓝 p, q.val.2 i = ψ i q.val.1 := by
      have hc : ContinuousAt (fun q : S => (q.val.1, q.val.2 i)) p :=
        (continuous_fst.comp continuous_subtype_val).continuousAt.prodMk
          ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)).continuousAt
      exact (hc.eventually (hLocal i)).mono (fun q h => h.mp (q.property.2 i))
    exact (eventually_all.mpr hNear).mono (fun _ h => funext h)
  have hNearF : ∀ᶠ q in 𝓝 p, ContinuousAt f q ∧ g (f q) = q := by
    filter_upwards [hGraph] with q hq
    have hEq : decode (f q) = q.val := Prod.ext rfl hq.symm
    have hP : cubicChartSolution d s (decode (f q)) := hEq.symm ▸ q.property
    refine ⟨(continuous_fst.comp continuous_subtype_val).continuousAt, Subtype.ext ?_⟩
    simp only [g, dif_pos hP, hEq]
  obtain ⟨U, hU, hOpen, ha⟩ := mem_nhds_iff.mp (hD.eventually_analyticAt.and hValid)
  have hVal (x : V (I := I)) (hx : x ∈ U) : (g x).val = decode x := by
    simp only [g, dif_pos (hU hx).2]
  have hNearG : ∀ᶠ x in 𝓝 a, ContinuousAt g x ∧ f (g x) = x ∧
      AnalyticAt ℂ (fun y => (g y).val) x := by
    filter_upwards [hOpen.eventually_mem ha] with x hx
    have hEq : (fun y => (g y).val) =ᶠ[𝓝 x] decode :=
      (hOpen.eventually_mem hx).mono (fun y hy => hVal y hy)
    have hAnalyticG : AnalyticAt ℂ (fun y => (g y).val) x := (hU hx).1.congr hEq.symm
    exact ⟨(tendsto_subtype_rng (f := g)).mpr hAnalyticG.continuousAt,
      congrArg Prod.fst (hVal x hx), hAnalyticG⟩
  obtain ⟨e, hp, _, he, hInv, _, hTarget⟩ :=
    openChart_of_eventually_inverse_on (rfl : f p = a) hg
      (P := fun _ => True) (hNearF.mono fun _ h => ⟨h.1, h.2, trivial⟩) hNearG
  refine ⟨e, hp, he, fun v hv => ?_⟩
  rw [hInv]
  exact hTarget v hv

/-- Where every cubic root is nonzero, the base projection is an
open coordinate on the cubic solution space. -/
theorem complexCubicSolutionSpace_projection_has_openChart
    (d : V (I := I) → ℂ) (s : I → V (I := I) → ℂ)
    (p : complexCubicSolutionSpace d s) (hd : AnalyticAt ℂ d p.val.1)
    (hs : ∀ i, AnalyticAt ℂ (s i) p.val.1) (hRoot : ∀ i, p.val.2 i ≠ 0) :
    ∃ e : OpenPartialHomeomorph (complexCubicSolutionSpace d s) (V (I := I)),
      p ∈ e.source ∧ (e : complexCubicSolutionSpace d s → V (I := I)) = fun q => q.val.1 := by
  obtain ⟨e, hp, he, _⟩ := complexCubicSolutionSpace_projection_has_analyticOpenChart d s p hd hs hRoot
  exact ⟨e, hp, he⟩

end

end Uniruledness.AbelianCover
