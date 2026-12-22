import Uniruledness.AbelianCover.NormalizationAnalyticFunctionVertexFrame
import Uniruledness.AbelianCover.ToricAnalyticCechCover

/-!
# Assembly of holomorphic character coefficients on a vertex
-/

namespace Uniruledness.AbelianCover

open CategoryTheory Filter Opposite Set TopologicalSpace Uniruledness.AppendixA
open scoped Topology

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev Y := toricComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev c (p : Z) := (normalizationComplexPoint_has_analyticChart p).choose.chart
private abbrev f := normalizationComplexProjectionTopCat

set_option backward.isDefEq.respectTransparency false in
/-- An identity between two holomorphic coefficients in a fixed vertex
frame can be tested on the finite cover. -/
theorem normalizationVertexCharacterCoefficient_eqOn
    (i : MaximalChart) (a : CoverCharacter) (U : Opens Y)
    {g h : V → ℂ} (hg : DifferentiableOn ℂ g (toricComplexVertexMap i ⁻¹' (U : Set Y)))
    (hh : DifferentiableOn ℂ h (toricComplexVertexMap i ⁻¹' (U : Set Y)))
    (hFrame : ∀ z, toricComplexVertexMap i z ∈ U → ∀ q : Z,
      ∀ hq : normalizationComplexProjection q = toricComplexVertexMap i z,
      normalizationVertexCharacterFrameValue i z q hq a * g z =
        normalizationVertexCharacterFrameValue i z q hq a * h z) :
    EqOn g h (toricComplexVertexMap i ⁻¹' (U : Set Y)) := by
  have hD : Dense (toricComplexVertexMap i ⁻¹' toricComplexBranchComplement) :=
    toricComplexBranchComplement_dense.preimage (toricComplexVertexMap_openEmbedding i).isOpenMap
  apply continuousOn_eqOn_of_dense hD
    (U.isOpen.preimage (toricComplexVertexMap_openEmbedding i).continuous) hg.continuousOn hh.continuousOn
  intro z hz
  obtain ⟨q, hq⟩ := normalizationComplexProjection_surjective (toricComplexVertexMap i z)
  exact mul_left_cancel₀ (normalizationVertexCharacterFrameValue_ne_zero i z q hq hz.2 a)
    (hFrame z hz.1 q hq)

private theorem projection_eq_vertex {i : MaximalChart} {U : Opens Y}
    (hU : U ≤ toricAnalyticVertexOpen i) (q : f.frameHom U) :
    normalizationComplexProjection q.val =
      toricComplexVertexMap i (toricComplexVertexChart i (normalizationComplexProjection q.val)) :=
  ((toricComplexVertexChart i).left_inv (hU q.property)).symm

private theorem frameValue_congr (i : MaximalChart) (a : CoverCharacter)
    {z w : V} {p q : Z} (hz : z = w) (hp : p = q)
    (h₁ : normalizationComplexProjection p = toricComplexVertexMap i z)
    (h₂ : normalizationComplexProjection q = toricComplexVertexMap i w) :
    normalizationVertexCharacterFrameValue i z p h₁ a =
      normalizationVertexCharacterFrameValue i w q h₂ a := by
  subst w
  subst q
  rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
/-- Multiplying a holomorphic coefficient by the actual character
frame gives a holomorphic function, including on all branch loci. -/
def normalizationAnalyticFunctionVertexAssembly (i : MaximalChart) (a : CoverCharacter)
    (U : Opens Y) (hU : U ≤ toricAnalyticVertexOpen i)
    (g : V → ℂ) (hg : DifferentiableOn ℂ g (toricComplexVertexMap i ⁻¹' (U : Set Y))) :
    holomorphicFunctions c (f.frameHom U) := by
  let F (q : f.frameHom U) := normalizationVertexCharacterFrameValue i
    (toricComplexVertexChart i (normalizationComplexProjection q.val)) q.val
    (projection_eq_vertex hU q) a * g (toricComplexVertexChart i (normalizationComplexProjection q.val))
  refine ⟨F, ?_⟩
  intro p x hx
  let q := (c p).symm x
  obtain ⟨B, e, A, hA, _, _, _, hBranch, hProj, hScale, hRoots, hSol⟩ :=
    normalizationComplexPoint_has_analyticChart_with_baseProjection_and_diagonalEncoding_and_equations q
  let t := (c p).symm.trans A.chart
  let w := t x
  let P (v : V) := (A.decode v).1
  let T := toricComplexVertexChart i ∘ toricComplexVertexMap A.baseIndex
  have hxt : x ∈ t.source := ⟨hx.1, hA⟩
  have hw : w ∈ A.chart.target := A.chart.map_source hA
  have hInv : A.chart.symm w = q := A.chart.left_inv hA
  have hq : normalizationComplexProjection (A.chart.symm w) =
      toricComplexVertexMap i (toricComplexVertexChart i (normalizationComplexProjection q)) := by
    rw [hInv]
    exact projection_eq_vertex hU ⟨q, hx.2⟩
  obtain ⟨u, hu, _, hFrame⟩ := A.vertexCharacterFrame_unit B e hScale hw hBranch hProj hSol
    (fun j hj h => hj ((hRoots j).mp h)) i _ hq a
  have ht : AnalyticAt ℂ t x :=
    (normalizationComplexPoint_has_analyticChart p).choose.transition_analyticAt A x hx.1 hA
  have hP : AnalyticAt ℂ P w := analyticAt_fst.comp (A.decode_analytic w hw)
  have hBase (v : V) (hv : v ∈ A.chart.target) :
      toricComplexVertexMap A.baseIndex (P v) = normalizationComplexProjection (A.chart.symm v) := by
    rw [A.base_coordinate v hv, normalizationChart_baseChart_eq_vertexMap]
  have hT : AnalyticAt ℂ T (P w) := by
    apply toricComplexVertexChart_transition_analyticAt
    constructor
    · change P w ∈ (toricComplexVertexChart A.baseIndex).target
      have hsource : toricComplexVertexMap A.baseIndex (P w) ∈ (toricComplexVertexChart A.baseIndex).source := by
        rw [toricComplexVertexChart_source]
        exact mem_range_self _
      simpa only [toricComplexVertexChart_apply_vertexMap] using
        (toricComplexVertexChart A.baseIndex).map_source hsource
    · change toricComplexVertexMap A.baseIndex (P w) ∈ (toricComplexVertexChart i).source
      rw [hBase w hw, hInv]
      exact hU hx.2
  have hTw : T (P w) ∈ toricComplexVertexMap i ⁻¹' (U : Set Y) := by
    change toricComplexVertexMap i (toricComplexVertexChart i (toricComplexVertexMap A.baseIndex (P w))) ∈ U
    rw [hBase w hw, hInv, ← projection_eq_vertex hU ⟨q, hx.2⟩]
    exact hx.2
  have hgAt : DifferentiableAt ℂ g (T (P w)) := (hg _ hTw).differentiableAt
    ((U.isOpen.preimage (toricComplexVertexMap_openEmbedding i).continuous).mem_nhds hTw)
  let M (v : V) := ∏ j ∈ B, v j ^ (cubicBranchWeight a (A.radicalOrder j.castSucc) : ℕ)
  have hM : AnalyticAt ℂ M w := B.analyticAt_fun_prod (fun j _ =>
    ((ContinuousLinearMap.proj (R := ℂ) j).analyticAt w).pow _)
  let L (v : V) := M v * u (P v) * g (T (P v))
  have huP : AnalyticAt ℂ (u ∘ P) w := hu.comp (f := P) hP
  have hTP : AnalyticAt ℂ (T ∘ P) w := hT.comp (f := P) hP
  have hL : DifferentiableAt ℂ L w :=
    (hM.mul huP).differentiableAt.mul (hgAt.comp w hTP.differentiableAt)
  apply DifferentiableAt.differentiableWithinAt
  apply (hL.comp x ht.differentiableAt).congr_of_eventuallyEq
  filter_upwards [ht.continuousAt.eventually hFrame, t.open_source.eventually_mem hxt,
    (cotangentChartDomain_open c (f.frameHom U) p).eventually_mem hx] with y hyF hy hyU
  obtain ⟨hyP, hyFrame⟩ := hyF
  have hY : A.chart.symm (t y) = (c p).symm y := A.chart.left_inv hy.2
  have hYt : t y ∈ A.chart.target := A.chart.map_source hy.2
  have hCoord : T (P (t y)) = toricComplexVertexChart i (normalizationComplexProjection ((c p).symm y)) := by
    change toricComplexVertexChart i (toricComplexVertexMap A.baseIndex (P (t y))) = _
    rw [hBase (t y) hYt, hY]
  rw [holomorphicFunctionInChart_apply c F p y hyU]
  change F ⟨(c p).symm y, hyU.2⟩ = L (t y)
  have hv := frameValue_congr i a hCoord hY hyP (projection_eq_vertex hU ⟨(c p).symm y, hyU.2⟩)
  dsimp only [F, L]
  exact congrArg₂ (· * ·) (hv.symm.trans hyFrame) (congrArg g hCoord.symm)

/-- Evaluation of an assembled section in the given base coordinates. -/
theorem normalizationAnalyticFunctionVertexAssembly_apply (i : MaximalChart) (a : CoverCharacter)
    (U : Opens Y) (hU : U ≤ toricAnalyticVertexOpen i)
    (g : V → ℂ) (hg : DifferentiableOn ℂ g (toricComplexVertexMap i ⁻¹' (U : Set Y)))
    (z : V) (q : f.frameHom U) (hq : normalizationComplexProjection q.val = toricComplexVertexMap i z) :
    (normalizationAnalyticFunctionVertexAssembly i a U hU g hg).val q =
      normalizationVertexCharacterFrameValue i z q.val hq a * g z := by
  have hz : toricComplexVertexChart i (normalizationComplexProjection q.val) = z := by
    rw [hq, toricComplexVertexChart_apply_vertexMap]
  exact congrArg₂ (· * ·) (frameValue_congr i a hz rfl (projection_eq_vertex hU q) hq) (congrArg g hz)

end

end Uniruledness.AbelianCover
