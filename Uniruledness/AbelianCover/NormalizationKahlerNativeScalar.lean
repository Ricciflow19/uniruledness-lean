import Uniruledness.AbelianCover.NormalizationKahlerScalarObstruction
import Uniruledness.AbelianCover.KahlerCoordinateScalarBridge

/-!
# The native scalar curvature obstruction on the original threefold
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap Filter Matrix
open scoped ComplexOrder ContDiff InnerProductSpace Matrix.Norms.Elementwise Topology

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev E := Fin 3 × Fin 2 → ℝ
local instance nativeScalarThreefoldCharts : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace
private abbrev c (p : Z) := chartAt V p
private abbrev A := holomorphicAtlasDerivative c

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- In any real linear coordinates, the Levi–Civita scalar curvature of
every Kähler metric on the original threefold is negative somewhere. -/
theorem normalizationKahlerNativeScalar_exists_negative_point
    (H : Z → V → Matrix (Fin 3) (Fin 3) ℂ) (η : closedChartTwoForms c A)
    (hH : ∀ i : Z, ContDiffOn ℝ 2 (H i) (c i).target)
    (hPos : ∀ i : Z, ∀ y ∈ (c i).target, (H i y).PosDef)
    (hAssoc : ∀ i : Z, ∀ x : V, x ∈ (c i).target → ∀ j l : Fin 3, ∀ a v : ℂ,
      η.val i x ![Pi.single j a, Pi.single l v] = (star a * H i x j l * v).im)
    (D : E ≃L[ℝ] V) :
    ∃ q : Z, ∃ hq : c q q ∈ (c q).target,
      let x := c q q
      let g := kahlerRealCoordinateMetric D (H q)
      coordinateScalarCurvature g (coordinateChristoffel g) (D.symm x) < 0 := by
  obtain ⟨q,hq,hTrace⟩ := normalizationKahlerScalar_exists_negative_point H η hH hPos hAssoc
  let x := c q q
  have hNear : ∀ᶠ y in 𝓝 x, y ∈ (c q).target := (c q).open_target.eventually_mem hq
  have hSmooth := smoothCompatibleChartForms_smooth (closedChartTwoForms_compatible η) q
  have hEq := kahlerCoordinateScalar_eq_realRicciTrace D (H q) (η.val q) x
    (hNear.mono fun y hy => (hH q).contDiffAt ((c q).open_target.mem_nhds hy))
    (hNear.mono fun y hy => hPos q y hy)
    (hNear.mono fun y hy => ⟨(hSmooth.contDiffAt ((c q).open_target.mem_nhds hy)).differentiableAt (by simp),
      closedChartTwoForms_closed η q y hy⟩)
    (hNear.mono (hAssoc q))
  letI : NormedAddCommGroup V := (H q x).toNormedAddCommGroup (hPos q x hq)
  letI : SeminormedAddCommGroup V := (H q x).toSeminormedAddCommGroup (hPos q x hq).posSemidef
  letI : InnerProductSpace ℂ V := (H q x).toInnerProductSpace (hPos q x hq).posSemidef
  letI : InnerProductSpace ℝ V := InnerProductSpace.complexToReal
  let b : OrthonormalBasis (Fin 3) ℂ V :=
    (stdOrthonormalBasis ℂ V).reindex (Fintype.equivFinOfCardEq (show Fintype.card (Fin 3) = Module.finrank ℂ V by simp)).symm
  refine ⟨q,hq,?_⟩
  change coordinateScalarCurvature (kahlerRealCoordinateMetric D (H q))
    (coordinateChristoffel (kahlerRealCoordinateMetric D (H q))) (D.symm x) < 0
  rw [hEq b]
  exact hTrace b

end

end Uniruledness.AbelianCover
