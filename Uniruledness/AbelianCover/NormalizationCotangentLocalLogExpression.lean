import Uniruledness.AbelianCover.NormalizationMixedCubicQuotientIdentity
import Uniruledness.AbelianCover.NormalizationAnalyticCotangentMixedDescent
import Uniruledness.AbelianCover.ToricAnalyticBranchFrame

/-!
# Local logarithmic expressions of the actual cotangent quotient
-/

namespace Uniruledness.AbelianCover

open CategoryTheory Filter Metric Opposite Set TopologicalSpace Uniruledness.AppendixA
open scoped Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints
private abbrev Y := toricComplexPoints
private abbrev c (p : Z) := (normalizationComplexPoint_has_analyticChart p).choose.chart
private abbrev f := normalizationComplexProjectionTopCat
private abbrev Ω := V →L[ℂ] ℂ

private theorem vertexCoordinate_mem_target (i : MaximalChart) (z : V) :
    z ∈ (toricComplexVertexChart i).target := by
  have h : toricComplexVertexMap i z ∈ (toricComplexVertexChart i).source := by
    rw [toricComplexVertexChart_source]
    exact mem_range_self z
  have h' := (toricComplexVertexChart i).map_source h
  rw [toricComplexVertexChart_apply_vertexMap] at h'
  exact h'

set_option maxRecDepth 4096 in
set_option maxHeartbeats 29000000 in
set_option backward.isDefEq.respectTransparency false in
/-- In every vertex chart, the unramified cotangent quotient is locally
a logarithmic covector in analytic coordinates cutting out the active
branches. A single nonvanishing unit changes all their defining equations
from the auxiliary vertex to the chosen vertex. -/
theorem normalizationAnalyticCotangentCharacter_exists_local_logExpression
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3) (a : CoverCharacter) (U : Opens Y)
    (ω : holomorphicCotangentSections c (f.frameHom U))
    (hEigen : ∀ g : CoverCharacter,
      (normalizationAnalyticCotangentCharacterDeck (complexCubeRootParameterOfPrimitive hξ) g).app
        (op U) ω = cubicDeckWeight ξ a g • ω)
    (i : MaximalChart) (η : V → Ω)
    (hη : ∀ (A : NormalizationComplexAnalyticChart),
      (∀ q ∈ A.chart.source, normalizationProjectionInVertex i q = A.chart q) →
      ∀ (z : V), toricComplexVertexMap i z ∈ (U : Set Y) ∩ toricComplexBranchComplement →
      z ∈ A.chart.target →
      ∀ hP : normalizationComplexProjection (A.chart.symm z) = toricComplexVertexMap i z,
      η z = (normalizationVertexCharacterFrameValue i z (A.chart.symm z) hP a)⁻¹ •
        normalizationAnalyticCotangentChartCoordinates A (f.frameHom U) ω z)
    (z₀ : V) (hz₀ : toricComplexVertexMap i z₀ ∈ U) :
    ∃ (W : Set V) (B : Finset (Fin 3)) (b : Fin 3 ↪ Fin 4) (L G : V → V) (m u : V → ℂ),
      IsOpen W ∧ z₀ ∈ W ∧ MapsTo (toricComplexVertexMap i) W U ∧
      (∀ z ∈ W, AnalyticAt ℂ L z ∧ AnalyticAt ℂ m z ∧ m z ≠ 0 ∧ AnalyticAt ℂ u z ∧ u z ≠ 0) ∧
      DifferentiableOn ℂ G W ∧
      (∀ j ∈ B, EqOn (fun z => L z j) (m * toricAnalyticBranchCoefficient (b j) i) W) ∧
      ∀ z ∈ W, toricComplexVertexMap i z ∈ toricComplexBranchComplement →
        η z = (u z)⁻¹ •
          (mixedCubicBaseLogCovector B (fun j => cubicBranchWeight a (b j)) (L z) (G z)).comp (fderiv ℂ L z) := by
  obtain ⟨q, hq⟩ := normalizationComplexProjection_surjective (toricComplexVertexMap i z₀)
  have hqU : q ∈ f.frameHom U := by
    change normalizationComplexProjection q ∈ U
    rwa [hq]
  obtain ⟨B, e, A, hA, he, _, _, hBranch, hProj, hScale, hRoots, hSol⟩ :=
    normalizationComplexPoint_has_analyticChart_with_baseProjection_and_diagonalEncoding_and_equations q
  let x₀ := A.chart q
  let P₀ := fun y : V => (A.decode y).1
  let p := P₀ x₀
  let S := toricAnalyticVertexCoordinates i A.baseIndex
  let T := toricAnalyticVertexCoordinates A.baseIndex i
  let L := (e : V → V) ∘ S
  let b : Fin 3 ↪ Fin 4 := ⟨fun j => A.radicalOrder j.castSucc, A.radicalOrder.injective.comp (Fin.castSucc_injective 3)⟩
  let w := fun j => cubicBranchWeight a (b j)
  have hx₀ : x₀ ∈ A.chart.target := A.chart.map_source hA
  have hInv : A.chart.symm x₀ = q := A.chart.left_inv hA
  have hBase (y : V) (hy : y ∈ A.chart.target) :
      normalizationComplexProjection (A.chart.symm y) = toricComplexVertexMap A.baseIndex (P₀ y) := by
    rw [A.base_coordinate y hy, normalizationChart_baseChart_eq_vertexMap]
  have hq' : normalizationComplexProjection (A.chart.symm x₀) = toricComplexVertexMap i z₀ :=
    hInv.symm ▸ hq
  have hp : toricComplexVertexMap A.baseIndex p = toricComplexVertexMap i z₀ := (hBase x₀ hx₀).symm.trans hq'
  have hs₀ : S z₀ = p := by
    unfold S toricAnalyticVertexCoordinates
    rw [← hp, toricComplexVertexChart_apply_vertexMap]
  have hZA : toricComplexVertexMap i z₀ ∈ (toricComplexVertexChart A.baseIndex).source := by
    rw [← hp, toricComplexVertexChart_source]
    exact mem_range_self p
  have hTgt := vertexCoordinate_mem_target i z₀
  have hS : AnalyticAt ℂ S z₀ :=
    toricComplexVertexChart_transition_analyticAt i A.baseIndex z₀ ⟨hTgt, hZA⟩
  obtain ⟨u₀, hu₀, huNZ, hFrame⟩ := A.vertexCharacterFrame_unit B e hScale hx₀ hBranch hProj hSol
    (fun j hj h => hj ((hRoots j).mp h)) i z₀ hq' a
  obtain ⟨R, hR, hDomain, hInertia⟩ := A.exists_mixedCubicPolydisc B e hScale hA hqU he.1 hProj hRoots
  obtain ⟨δ, hδ, hSmall⟩ := Metric.mem_nhds_iff.mp hFrame
  let r := min R δ
  have hr : 0 < r := lt_min hR hδ
  let C := complexCoordinatePolydisc x₀ (fun _ => r)
  have hBig : C ⊆ complexCoordinatePolydisc x₀ (fun _ => R) := by
    rw [show C = ball x₀ r from complexCoordinatePolydisc_const_radius x₀ hr,
      complexCoordinatePolydisc_const_radius x₀ hR]
    exact ball_subset_ball (min_le_left _ _)
  have hC (j : Fin 3) (hj : j ∈ B) : x₀ j = 0 :=
    A.branch_coordinate_zero B hScale hA hj ((hRoots j).mpr hj)
  have hD (y : V) (hy : y ∈ C) := hDomain y (hBig hy)
  have hI (j : Fin 3) (hj : j ∈ B) (μ : rootsOfUnity 3 ℂ) (y : V) (hy : y ∈ C) :=
    hInertia j hj μ y (hBig hy)
  obtain ⟨g, hg, hFactor⟩ := A.cotangentCharacter_mixedDescent hξ a U ω hEigen B e hScale q r hr hC hD hI
  let s (_ : Fin 3) := r / 2
  have hSr (j : Fin 3) (_ : j ∈ B) : 0 < s j ∧ s j < r := by dsimp [s]; constructor <;> linarith
  let Base := complexCoordinatePolydisc x₀ (mixedCubicPolydiscRadii B (fun j => s j ^ 3) (fun _ => r))
  let Source := complexCoordinatePolydisc x₀ (mixedCubicPolydiscRadii B s (fun _ => r))
  have hSource : Source ⊆ C := by
    intro y hy j
    by_cases hj : j ∈ B
    · apply ball_subset_ball (hSr j hj).2.le
      simpa [mixedCubicPolydiscRadii, hj] using hy j
    · simpa [mixedCubicPolydiscRadii, hj] using hy j
  have he₀ : e p = x₀ := by
    have h : e p = mixedCubicBaseCoordinates B x₀ := hProj.self_of_nhds
    rw [h]
    funext j
    by_cases hj : j ∈ B
    · simp [mixedCubicBaseCoordinates, hj, hC j hj]
    · simp [mixedCubicBaseCoordinates, hj]
  have hpB : e p ∈ Base := by
    rw [he₀]
    intro j
    apply mem_ball_self
    by_cases hj : j ∈ B
    · simpa [mixedCubicPolydiscRadii, hj] using pow_pos (hSr j hj).1 3
    · simpa [mixedCubicPolydiscRadii, hj] using hr
  have hL : AnalyticAt ℂ L z₀ := (show AnalyticAt ℂ e (S z₀) by rw [hs₀]; exact he.2.1).comp hS
  let u := u₀ ∘ S
  have hu : AnalyticAt ℂ u z₀ := (show AnalyticAt ℂ u₀ (S z₀) by rw [hs₀]; exact hu₀).comp hS
  have hES : S z₀ ∈ e.source := by rw [hs₀]; exact he.1
  have hNear : ∀ᶠ z in 𝓝 z₀, L z ∈ Base ∧ AnalyticAt ℂ L z ∧ AnalyticAt ℂ u z ∧ u z ≠ 0 ∧
      S z ∈ e.source ∧ toricComplexVertexMap i z ∈ (toricComplexVertexChart A.baseIndex).source ∧
      toricComplexVertexMap i z ∈ U := by
    have hOpen := (toricComplexVertexMap_openEmbedding i).continuous.continuousAt (x := z₀)
    filter_upwards [hL.continuousAt.eventually ((complexCoordinatePolydisc_isOpen _ _).eventually_mem
      (show L z₀ ∈ Base from by change e (S z₀) ∈ Base; rw [hs₀]; exact hpB)),
      hL.eventually_analyticAt, hu.eventually_analyticAt,
      hu.continuousAt.eventually (isOpen_compl_singleton.eventually_mem
        (show u z₀ ≠ 0 from by change u₀ (S z₀) ≠ 0; rw [hs₀]; exact huNZ)),
      hS.continuousAt.eventually (e.open_source.eventually_mem hES),
      hOpen.eventually ((toricComplexVertexChart A.baseIndex).open_source.eventually_mem hZA),
      hOpen.eventually (U.isOpen.eventually_mem hz₀)] with z h₁ h₂ h₃ h₄ h₅ h₆ h₇
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
  obtain ⟨W, hW, hOpen, hzW⟩ := _root_.mem_nhds_iff.mp hNear
  have hSZ (z : V) (hz : z ∈ W) :
      toricComplexVertexMap A.baseIndex (S z) = toricComplexVertexMap i z :=
    (toricComplexVertexChart A.baseIndex).left_inv (hW hz).2.2.2.2.2.1
  let m := toricComplexBranchFrameChange A.baseIndex i ∘ S
  have hM (z : V) (hz : z ∈ W) :
      AnalyticAt ℂ m z ∧ m z ≠ 0 ∧ ∀ j ∈ B, L z j = m z * toricAnalyticBranchCoefficient (b j) i z := by
    have hs : AnalyticAt ℂ S z := by
      apply toricComplexVertexChart_transition_analyticAt
      exact ⟨vertexCoordinate_mem_target i z, (hW hz).2.2.2.2.2.1⟩
    obtain ⟨hA, hNZ, hB⟩ := toricComplexBranchFrameChange_spec A.baseIndex i (S z) z (hSZ z hz)
    refine ⟨hA.comp hs, hNZ, fun j hj => ?_⟩
    change e (S z) j = _
    rw [hBranch j hj]
    exact hB (b j)
  let G := fun z j => g j (L z)
  refine ⟨W, B, b, L, G, m, u, hOpen, hzW, fun _ hz => (hW hz).2.2.2.2.2.2, ?_, ?_, ?_, ?_⟩
  · exact fun z hz => ⟨(hW hz).2.1, (hM z hz).1, (hM z hz).2.1, (hW hz).2.2.1, (hW hz).2.2.2.1⟩
  · apply differentiableOn_pi.mpr
    intro j
    exact (hg j).comp (fun z hz => (hW hz).2.1.differentiableAt.differentiableWithinAt) (fun _ hz => (hW hz).1)
  · exact fun j hj z hz => (hM z hz).2.2 j hj
  · intro z hz hUnram
    obtain ⟨hzB, hzL, _, huz, hzE, _, hzU⟩ := hW hz
    obtain ⟨y, hy, hY⟩ := mixedCubicBaseCoordinates_surjOn_polydisc B x₀ s (fun _ => r)
      hC (fun j hj => (hSr j hj).1) hzB
    have hyD := hD y (hSource hy)
    have hyP : P₀ y = S z := e.injOn hyD.2.2.1 hzE (hyD.2.2.2.trans hY)
    have hLift : normalizationComplexProjection (A.chart.symm y) = toricComplexVertexMap i z :=
      (hBase y hyD.1).trans ((congrArg (toricComplexVertexMap A.baseIndex) hyP).trans (hSZ z hz))
    have hTZ : T (P₀ y) = z := by
      unfold T toricAnalyticVertexCoordinates
      rw [← hBase y hyD.1, hLift, toricComplexVertexChart_apply_vertexMap]
    have hyδ : y ∈ ball x₀ δ :=
      ball_subset_ball (min_le_right _ _) ((complexCoordinatePolydisc_const_radius x₀ hr).subset (hSource hy))
    obtain ⟨hQ, hMon⟩ := hSmall hyδ
    have hV : normalizationVertexCharacterFrameValue i z (A.chart.symm y) hLift a =
        (∏ j ∈ B, y j ^ (w j : ℕ)) * u z := by
      have hAt (z' : V) (hz' : z' = T (P₀ y))
          (hLift' : normalizationComplexProjection (A.chart.symm y) = toricComplexVertexMap i z') :
          normalizationVertexCharacterFrameValue i z' (A.chart.symm y) hLift' a =
            (∏ j ∈ B, y j ^ (w j : ℕ)) * u₀ (P₀ y) := by
        subst z'
        exact hMon
      rw [hAt z hTZ.symm hLift, hyP]
      rfl
    let P := normalizationProjectionInVertex i ∘ A.chart.symm
    have hPy : P y = z := by
      change toricComplexVertexChart i (normalizationComplexProjection (A.chart.symm y)) = z
      rw [hLift, toricComplexVertexChart_apply_vertexMap]
    have hNear' : L ∘ P =ᶠ[𝓝 y] mixedCubicBaseCoordinates B := by
      have hOpenC := (complexCoordinatePolydisc_isOpen _ _).eventually_mem (hSource hy)
      have hCont : ContinuousAt (normalizationComplexProjection ∘ A.chart.symm) y :=
        normalizationComplexProjection_continuous.continuousAt.comp (A.chart.symm.continuousAt hyD.1)
      have hSrc : normalizationComplexProjection (A.chart.symm y) ∈ (toricComplexVertexChart i).source := by
        rw [hLift, toricComplexVertexChart_source]
        exact mem_range_self z
      filter_upwards [hOpenC, hCont.eventually ((toricComplexVertexChart i).open_source.eventually_mem hSrc)] with v hv hI
      have hvD := hD v hv
      have hInv' := (toricComplexVertexChart i).left_inv hI
      change e (toricComplexVertexChart A.baseIndex (toricComplexVertexMap i
        (toricComplexVertexChart i (normalizationComplexProjection (A.chart.symm v))))) = _
      change toricComplexVertexMap i (toricComplexVertexChart i (normalizationComplexProjection (A.chart.symm v))) =
        normalizationComplexProjection (A.chart.symm v) at hInv'
      rw [hInv', hBase v hvD.1, toricComplexVertexChart_apply_vertexMap]
      exact hvD.2.2.2
    have hDP : DifferentiableAt ℂ P y := by
      have hA : AnalyticAt ℂ T (P₀ y) := by
        apply toricComplexVertexChart_transition_analyticAt
        refine ⟨vertexCoordinate_mem_target A.baseIndex (P₀ y), ?_⟩
        change toricComplexVertexMap A.baseIndex (P₀ y) ∈ (toricComplexVertexChart i).source
        rw [← hBase y hyD.1, hLift, toricComplexVertexChart_source]
        exact mem_range_self z
      apply (hA.comp (analyticAt_fst.comp (A.decode_analytic y hyD.1))).differentiableAt.congr_of_eventuallyEq
      filter_upwards [A.chart.open_target.eventually_mem hyD.1] with v hv
      exact congrArg (toricComplexVertexChart i) (hBase v hv)
    have hy₀ (j : Fin 3) (hj : j ∈ B) : y j ≠ 0 := by
      have hUnram' : toricComplexVertexMap A.baseIndex (P₀ y) ∈ toricComplexBranchComplement :=
        ((hBase y hyD.1).symm.trans hLift).symm ▸ hUnram
      have hn := (toricComplexBranchComplement_chart A.baseIndex _ (toricComplexVertexMap_schemePoint _) _).mp hUnram' (b j)
      intro h0
      apply hn
      change MvPolynomial.aeval (P₀ y) (hBranchPolynomialSection ℂ A.baseIndex (A.radicalOrder j.castSucc)) = 0
      rw [← hBranch j hj]
      exact (congrFun hyD.2.2.2 j).trans (by simp [mixedCubicBaseCoordinates, hj, h0])
    obtain ⟨hSurj, hPull⟩ := normalizationAnalyticCotangentUnramifiedQuotient_pullback i a U ω η hη A y z
      ⟨hyD.1, hyD.2.1⟩ ⟨hzU, hUnram⟩ hLift
    have hω (j : Fin 3) := (hFactor y hy).2.2.2 j
    rw [hyD.2.2.2, hY] at hω
    rw [hV] at hPull
    exact mixedCubicBaseLogCovector_eq_quotient B w y z (G z) P L hDP hzL.differentiableAt hPy
      hNear' hSurj hy₀ (u z) huz _ (η z) hω hPull

end

end Uniruledness.AbelianCover
