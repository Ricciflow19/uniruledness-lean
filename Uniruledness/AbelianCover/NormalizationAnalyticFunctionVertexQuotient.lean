import Uniruledness.AbelianCover.NormalizationAnalyticCharacterUnitFrame
import Uniruledness.AbelianCover.NormalizationAnalyticFunctionMixedDescent

/-!
# Local holomorphic quotients by character frame functions
-/

namespace Uniruledness.AbelianCover

open CategoryTheory Filter Metric Opposite Set TopologicalSpace Uniruledness.AppendixA
open scoped Topology

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev Y := toricComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev c (p : Z) := (normalizationComplexPoint_has_analyticChart p).choose.chart
private abbrev f := normalizationComplexProjectionTopCat

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
/-- A holomorphic scalar character is locally its vertex frame times
a holomorphic function of the base variables. For each nearby base
point the expression is realized on the chosen mixed cubic chart. -/
theorem normalizationAnalyticFunctionCharacter_vertexQuotient_local
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3) (a : CoverCharacter) (U : Opens Y)
    (b : holomorphicFunctions c (f.frameHom U))
    (hEigen : ∀ g : CoverCharacter,
      (normalizationAnalyticFunctionCharacterDeck (complexCubeRootParameterOfPrimitive hξ) g).app
        (op U) b = cubicDeckWeight ξ a g • b)
    (i : MaximalChart) (z₀ : V) (q : Z)
    (hq : normalizationComplexProjection q = toricComplexVertexMap i z₀)
    (hqU : q ∈ f.frameHom U) :
    ∃ (W : Set V) (g : V → ℂ), IsOpen W ∧ z₀ ∈ W ∧
      MapsTo (toricComplexVertexMap i) W U ∧ DifferentiableOn ℂ g W ∧
      ∀ z ∈ W, ∃ (q' : Z) (hq' : normalizationComplexProjection q' = toricComplexVertexMap i z)
        (hu : q' ∈ f.frameHom U),
        b.val ⟨q', hu⟩ = normalizationVertexCharacterFrameValue i z q' hq' a * g z := by
  obtain ⟨B, e, A, hA, he, _, _, hBranch, hProj, hScale, hRoots, hSol⟩ :=
    normalizationComplexPoint_has_analyticChart_with_baseProjection_and_diagonalEncoding_and_equations q
  let x₀ := A.chart q
  let P (v : V) := (A.decode v).1
  let p := P x₀
  let T := toricComplexVertexChart i ∘ toricComplexVertexMap A.baseIndex
  let S := toricComplexVertexChart A.baseIndex ∘ toricComplexVertexMap i
  let F := normalizationAnalyticFunctionInChart A (f.frameHom U) b
  let m (j : Fin 3) := cubicBranchWeight a (A.radicalOrder j.castSucc)
  have hxA : x₀ ∈ A.chart.target := A.chart.map_source hA
  have hInv : A.chart.symm x₀ = q := A.chart.left_inv hA
  have hBase (y : V) (hy : y ∈ A.chart.target) :
      normalizationComplexProjection (A.chart.symm y) = toricComplexVertexMap A.baseIndex (P y) := by
    rw [A.base_coordinate y hy, normalizationChart_baseChart_eq_vertexMap]
  have hq' : normalizationComplexProjection (A.chart.symm x₀) = toricComplexVertexMap i z₀ :=
    hInv.symm ▸ hq
  have hp : toricComplexVertexMap A.baseIndex p = toricComplexVertexMap i z₀ := (hBase x₀ hxA).symm.trans hq'
  have hs0 : S z₀ = p := (congrArg (toricComplexVertexChart A.baseIndex) hp.symm).trans
    (toricComplexVertexChart_apply_vertexMap A.baseIndex p)
  have hZA : toricComplexVertexMap i z₀ ∈ (toricComplexVertexChart A.baseIndex).source := by
    rw [← hp, toricComplexVertexChart_source]
    exact mem_range_self p
  have hTgt : z₀ ∈ (toricComplexVertexChart i).target := by
    have h := (toricComplexVertexChart i).map_source
      (show toricComplexVertexMap i z₀ ∈ (toricComplexVertexChart i).source from
        (toricComplexVertexChart_source i).symm ▸ mem_range_self z₀)
    rw [toricComplexVertexChart_apply_vertexMap] at h
    exact h
  have hS : AnalyticAt ℂ S z₀ :=
    toricComplexVertexChart_transition_analyticAt i A.baseIndex z₀ ⟨hTgt, hZA⟩
  obtain ⟨u, hu, hu₀, hFrame⟩ := A.vertexCharacterFrame_unit B e hScale hxA hBranch hProj hSol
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
  have hF : DifferentiableOn ℂ F C :=
    (normalizationAnalyticFunctionInChart_differentiableOn A (f.frameHom U) b).mono
      (fun y hy => ⟨(hDomain y (hBig hy)).1, (hDomain y (hBig hy)).2.1⟩)
  have hC (j : Fin 3) (hj : j ∈ B) : x₀ j = 0 :=
    A.branch_coordinate_zero B hScale hA hj ((hRoots j).mpr hj)
  have hWeight (j : Fin 3) (hj : j ∈ B) (k : Fin 3) (x : V) (hx : x ∈ C) :
      F (Function.update x j (ξ ^ (k : ℕ) * x j)) = ξ ^ ((k : ℕ) * (m j : ℕ)) * F x :=
    normalizationAnalyticFunctionCharacter_inertiaWeight hξ a U b hEigen A j k x
      ⟨(hDomain x (hBig hx)).1, (hDomain x (hBig hx)).2.1⟩
      (fun μ => hInertia j hj μ x (hBig hx))
  let s (_ : Fin 3) := r / 2
  have hSr (j : Fin 3) (_ : j ∈ B) : 0 < s j ∧ s j < r := by dsimp [s]; constructor <;> linarith
  obtain ⟨G, hG, hFactor⟩ := mixedCubicPolydisc_weightedDescent hξ B m x₀ s (fun _ => r)
    hC hSr F hF hWeight
  let Base := complexCoordinatePolydisc x₀ (mixedCubicPolydiscRadii B (fun j => s j ^ 3) (fun _ => r))
  let Source := complexCoordinatePolydisc x₀ (mixedCubicPolydiscRadii B s (fun _ => r))
  have hSource : Source ⊆ C := by
    intro y hy j
    by_cases hj : j ∈ B
    · apply ball_subset_ball (hSr j hj).2.le
      simpa [mixedCubicPolydiscRadii, hj] using hy j
    · simpa [mixedCubicPolydiscRadii, hj] using hy j
  have he0 : e p = x₀ := by
    have h : e p = mixedCubicBaseCoordinates B x₀ := hProj.self_of_nhds
    rw [h]
    funext j
    by_cases hj : j ∈ B
    · simp [mixedCubicBaseCoordinates, hj, hC j hj]
    · simp [mixedCubicBaseCoordinates, hj]
  have hpB : e p ∈ Base := by
    rw [he0]
    intro j
    apply mem_ball_self
    by_cases hj : j ∈ B
    · exact show 0 < mixedCubicPolydiscRadii B (fun j => s j ^ 3) (fun _ => r) j by
        simpa [mixedCubicPolydiscRadii, hj] using pow_pos (hSr j hj).1 3
    · simpa [mixedCubicPolydiscRadii, hj] using hr
  let L := (e : V → V) ∘ S
  have heS : AnalyticAt ℂ e (S z₀) := by rw [hs0]; exact he.2.1
  have hL : AnalyticAt ℂ L z₀ := heS.comp (f := S) hS
  let u' := u ∘ S
  have huS : AnalyticAt ℂ u (S z₀) := by rw [hs0]; exact hu
  have hu' : AnalyticAt ℂ u' z₀ := huS.comp (f := S) hS
  have hES : S z₀ ∈ e.source := by rw [hs0]; exact he.1
  have hZ₀ : toricComplexVertexMap i z₀ ∈ U := hq ▸ hqU
  have hiOpen : ContinuousAt (toricComplexVertexMap i) z₀ :=
    (toricComplexVertexMap_openEmbedding i).continuous.continuousAt
  have hNear : ∀ᶠ z in 𝓝 z₀, L z ∈ Base ∧ AnalyticAt ℂ L z ∧
      AnalyticAt ℂ u' z ∧ u' z ≠ 0 ∧ S z ∈ e.source ∧
      toricComplexVertexMap i z ∈ (toricComplexVertexChart A.baseIndex).source ∧
      toricComplexVertexMap i z ∈ U := by
    filter_upwards [hL.continuousAt.eventually ((complexCoordinatePolydisc_isOpen _ _).eventually_mem
      (show L z₀ ∈ Base from by change e (S z₀) ∈ Base; rw [hs0]; exact hpB)),
      hL.eventually_analyticAt, hu'.eventually_analyticAt,
      hu'.continuousAt.eventually (isOpen_compl_singleton.eventually_mem
        (show u' z₀ ≠ 0 from by change u (S z₀) ≠ 0; rw [hs0]; exact hu₀)),
      hS.continuousAt.eventually (e.open_source.eventually_mem hES),
      hiOpen.eventually ((toricComplexVertexChart A.baseIndex).open_source.eventually_mem hZA),
      hiOpen.eventually (U.isOpen.eventually_mem hZ₀)] with z h₁ h₂ h₃ h₄ h₅ h₆ h₇
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
  obtain ⟨W, hW, hOpen, hz₀⟩ := _root_.mem_nhds_iff.mp hNear
  let g (z : V) := G (L z) / u' z
  refine ⟨W, g, hOpen, hz₀, fun z hz => (hW hz).2.2.2.2.2.2, ?_, ?_⟩
  · intro z hz
    obtain ⟨hzB, hzL, hzU, hzNZ, _⟩ := hW hz
    have hGAt : DifferentiableAt ℂ G (L z) :=
      (hG (L z) hzB).differentiableAt ((complexCoordinatePolydisc_isOpen _ _).mem_nhds hzB)
    have hComp : DifferentiableAt ℂ (G ∘ L) z := hGAt.comp z hzL.differentiableAt
    have hInv : DifferentiableAt ℂ (fun y => (u' y)⁻¹) z := (hzU.inv hzNZ).differentiableAt
    have hProd : DifferentiableAt ℂ (fun y => G (L y) * (u' y)⁻¹) z := hComp.mul hInv
    simpa only [g, div_eq_mul_inv] using hProd.differentiableWithinAt (s := W)
  · intro z hz
    obtain ⟨hzB, _, _, hzU, hzE, hzA, _⟩ := hW hz
    obtain ⟨y, hy, hY⟩ := mixedCubicBaseCoordinates_surjOn_polydisc B x₀ s (fun _ => r)
      hC (fun j hj => (hSr j hj).1) hzB
    have hyD := hDomain y (hBig (hSource hy))
    have hyP : P y = S z := e.injOn hyD.2.2.1 hzE (hyD.2.2.2.trans hY)
    have hZ : toricComplexVertexMap A.baseIndex (S z) = toricComplexVertexMap i z :=
      (toricComplexVertexChart A.baseIndex).left_inv hzA
    have hTZ : T (P y) = z := by
      change toricComplexVertexChart i (toricComplexVertexMap A.baseIndex (P y)) = z
      rw [hyP, hZ, toricComplexVertexChart_apply_vertexMap]
    have hyδ : y ∈ ball x₀ δ :=
      ball_subset_ball (min_le_right _ _) ((complexCoordinatePolydisc_const_radius x₀ hr).subset (hSource hy))
    obtain ⟨hProjY, hMon⟩ := hSmall hyδ
    have hLift : normalizationComplexProjection (A.chart.symm y) = toricComplexVertexMap i z :=
      hProjY.trans (congrArg (toricComplexVertexMap i) hTZ)
    refine ⟨A.chart.symm y, hLift, hyD.2.1, ?_⟩
    have hV : normalizationVertexCharacterFrameValue i z (A.chart.symm y) hLift a =
        (∏ j ∈ B, y j ^ (m j : ℕ)) * u' z := by
      have hAt (z' : V) (hz' : z' = T (P y))
          (hLift' : normalizationComplexProjection (A.chart.symm y) = toricComplexVertexMap i z') :
          normalizationVertexCharacterFrameValue i z' (A.chart.symm y) hLift' a =
            (∏ j ∈ B, y j ^ (m j : ℕ)) * u (P y) := by
        subst z'
        exact hMon
      have hP' : u (P y) = u' z := congrArg u hyP
      rw [hAt z hTZ.symm hLift, hP']
    have hFn : b.val ⟨A.chart.symm y, hyD.2.1⟩ = F y :=
      (holomorphicFunctionInChart_apply (fun _ : Unit => A.chart) b.val () y ⟨hyD.1, hyD.2.1⟩).symm
    rw [hFn, hV, ← hFactor y hy, hY]
    change (∏ j ∈ B, y j ^ (m j : ℕ)) * G (L z) =
      ((∏ j ∈ B, y j ^ (m j : ℕ)) * u' z) * (G (L z) / u' z)
    field_simp [hzU]

end

end Uniruledness.AbelianCover
