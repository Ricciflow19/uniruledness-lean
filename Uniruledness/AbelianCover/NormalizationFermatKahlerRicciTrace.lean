import Uniruledness.AbelianCover.NormalizationFermatKahlerObstruction
import Uniruledness.AbelianCover.KahlerScalarTraceOnAtlasModel

/-!
# Negative real Ricci trace for every Kähler form on the actual products
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap MeasureTheory Set
open scoped BigOperators ComplexOrder ContDiff InnerProductSpace Matrix.Norms.Elementwise

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev W (m : ℕ) := Fin m → ℂ
private abbrev E (m : ℕ) := V × W m
private abbrev P (m : ℕ) := Fin 3 ⊕ Fin m

local instance fermatTraceCharts : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace
private abbrev c (p : Z) := chartAt V p
private abbrev A {M Y I : Type*} [TopologicalSpace M] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (e : I → OpenPartialHomeomorph M Y) := fun i j x => fderiv ℂ ((e i).symm.trans (e j)) x
private abbrev C {m : ℕ} (F : FermatPowerConvexAtlas m) := holomorphicProductCharts c F.chart
private abbrev model (m : ℕ) : (P m → ℂ) ≃L[ℂ] E m := productHermitianCoordinateEquiv ℂ 3 m

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The negative scalar coefficient on the constructed products is a
negative real Ricci trace of the associated positive Hermitian metric,
in any unitary frame at the indicated point. -/
theorem normalizationFermatExample_kahlerRicciTrace_exists_negative_point {m : ℕ}
    (F : FermatPowerConvexAtlas m) (form : closedChartTwoForms (C F) (A (C F)))
    (hJ : form ∈ realOneOneChartForms (C F) (A (C F)))
    (hPos : ∀ i x, x ∈ (C F i).target → PositiveOnComplexLines (form.val i x)) :
    ∃ (i : Z × F.points) (x : E m), x ∈ (C F i).target ∧
      let e := model m
      let H := atlasKahlerHermitianMatrix e form i ∘ e
      let z := e.symm x
      ∃ hp : (H z).PosDef,
        let R := localComplexConnectionCurvature (kahlerCoordinateMatrixConnection H) z
        letI : NormedAddCommGroup (P m → ℂ) := (H z).toNormedAddCommGroup hp
        letI : SeminormedAddCommGroup (P m → ℂ) := (H z).toSeminormedAddCommGroup hp.posSemidef
        letI : InnerProductSpace ℂ (P m → ℂ) := (H z).toInnerProductSpace hp.posSemidef
        ∀ b : OrthonormalBasis (P m) ℂ (P m → ℂ),
          (∑ a : P m × Fin 2, kahlerRealRicciContraction b (fun u v => (R u v).mulVecLin)
            (kahlerRealOrthonormalFrame b a) (kahlerRealOrthonormalFrame b a)) < 0 := by
  obtain ⟨t,w,S,hwNonneg,hwOne,hwSupp,hwSmooth,hS,hPair,hNeg,⟨i,x,hx,hs⟩⟩ :=
    normalizationFermatExample_kahlerObstruction F form hJ hPos
  have hDim : Fintype.card (P m) = 2 + m + 1 := by simp; omega
  obtain ⟨hp,hTrace⟩ := atlasKahlerScalarWedge_eq_realRicciTrace (2 + m) hDim (model m)
    form hJ hPos i x hx (S i x) (hS i x hx)
  refine ⟨i,x,hx,hp,?_⟩
  dsimp only
  intro b
  exact (hTrace b) ▸ hs

end

end Uniruledness.AbelianCover
