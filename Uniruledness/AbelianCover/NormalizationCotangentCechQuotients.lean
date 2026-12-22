import Uniruledness.AbelianCover.NormalizationCotangentChartEvaluation
import Uniruledness.AbelianCover.ToricAnalyticLogCechResidueElimination

/-!
# The quotient of an actual analytic cotangent Čech cocycle
-/

namespace Uniruledness.AbelianCover

open CategoryTheory Opposite Set TopologicalSpace Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints
private abbrev Y := toricComplexPoints
private abbrev Ω := V →L[ℂ] ℂ
private abbrev c (p : Z) := (normalizationComplexPoint_has_analyticChart p).choose.chart
private abbrev f := normalizationComplexProjectionTopCat
private abbrev P := normalizationAnalyticCotangentDirectImage.obj
private abbrev U := toricAnalyticVertexOpen
private abbrev twist (a : CoverCharacter) := liftCoordinates ⟨0, 0, -(characterDegree a : ℤ)⟩
private abbrev overlap (i : MaximalChart) (J : Finset MaximalChart) :=
  puncturedCoordinates (toricCechPuncturedCoordinates i J)

private theorem overlapOpen_le {J T : Finset MaximalChart} (h : J ⊆ T) :
    T.inf U ≤ J.inf U :=
  Finset.le_inf (fun _ hi => Finset.inf_le (h hi))

private theorem projectionOpen_le {J T : Finset MaximalChart} (h : J ⊆ T) :
    f.frameHom (T.inf U) ≤ f.frameHom (J.inf U) := fun _ hP => overlapOpen_le h hP

set_option maxRecDepth 4096 in
set_option maxHeartbeats 22500000 in
set_option synthInstance.maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The vertex quotients of an actual cotangent Čech cocycle satisfy
the negative H covector cocycle equation on the unramified locus. -/
theorem normalizationAnalyticCotangentCechQuotients_closed
    (a : CoverCharacter) (ω : ModulePresheafCechOne P U)
    (hClosed : modulePresheafCechDifferentialOne P U ω = 0)
    (η : MaximalChart → MaximalChart → V → Ω)
    (hη : ∀ i j, IsUnramifiedVertexCotangentQuotient i a (({i, j} : Finset MaximalChart).inf U) (ω i j) (η i j)) :
    ∀ i j l, EqOn (toricAnalyticCovectorCechDOne (twist a) η i j l) 0
      (overlap i {i, j, l} ∩ toricAnalyticUnbranchedCoordinates i) := by
  intro i j l z hz
  let J : Finset MaximalChart := {i, j, l}
  let W := J.inf U
  have hW : toricComplexVertexMap i z ∈ W := (toricComplexVertexMap_mem_analyticCech_intersection i J z).mpr hz.1
  have hUnram : toricComplexVertexMap i z ∈ toricComplexBranchComplement :=
    (toricComplexBranchComplement_chart i _ (toricComplexVertexMap_schemePoint i) z).mpr hz.2
  obtain ⟨q, hq⟩ := normalizationComplexProjection_surjective (toricComplexVertexMap i z)
  obtain ⟨A, hA, hIndex, hCoord⟩ := normalizationProjectionInVertex_exists_analyticChart i q (hq.symm ▸ hUnram) z hq
  have he : A.chart q = z := by
    rw [← hCoord q hA, normalizationProjectionInVertex, hq, toricComplexVertexChart_apply_vertexMap]
  have hzA : z ∈ A.chart.target := he ▸ A.chart.map_source hA
  have hqA : A.chart.symm z = q := he ▸ A.chart.left_inv hA
  have hi : normalizationComplexProjection (A.chart.symm z) = toricComplexVertexMap i z :=
    (congrArg normalizationComplexProjection hqA).trans hq
  have hzW : z ∈ holomorphicCotangentExtraChartDomain A.chart (f.frameHom W) := by
    refine ⟨hzA, ?_⟩
    change normalizationComplexProjection (A.chart.symm z) ∈ W
    rwa [hi]
  let v := (normalizationVertexCharacterFrameValue i z (A.chart.symm z) hi a)⁻¹
  let E := normalizationAnalyticCotangentChartEvaluation A (f.frameHom W) z hzW
  have hEval {T : Finset MaximalChart} (hT : T ⊆ J)
      (s : ModulePresheafCechSection P U T) :
      E (modulePresheafCechRes P U hT s) =
        normalizationAnalyticCotangentChartCoordinates A (f.frameHom (T.inf U)) s z :=
    (normalizationAnalyticCotangentChartEvaluation_restrict A (projectionOpen_le hT) z hzW s).trans
      (normalizationAnalyticCotangentChartEvaluation_apply _ _ _ _ _)
  let hjl : ({j, l} : Finset MaximalChart) ⊆ J := by simp [J]
  let hil : ({i, l} : Finset MaximalChart) ⊆ J := by simp [J]
  let hij : ({i, j} : Finset MaximalChart) ⊆ J := by simp [J]
  have hJL := (hη j l).transport_evaluate a _ (ω j l) i j J (by simp [J]) z hz
    (overlapOpen_le hjl hW) A hIndex hCoord hzA hi
  have hIL := hη i l A hCoord z ⟨overlapOpen_le hil hW, hUnram⟩ hzA hi
  have hIJ := hη i j A hCoord z ⟨overlapOpen_le hij hW, hUnram⟩ hzA hi
  have hR := congrFun (congrFun (congrFun hClosed i) j) l
  change modulePresheafCechRes P U hjl (ω j l) - modulePresheafCechRes P U hil (ω i l) +
    modulePresheafCechRes P U hij (ω i j) = (0 : ModulePresheafCechSection P U J) at hR
  have hAt := congrArg (fun s => v • E s) hR
  simp only [map_sub, map_add, map_zero, smul_add, smul_sub] at hAt
  rw [hEval hjl, hEval hil, hEval hij] at hAt
  change v • normalizationAnalyticCotangentChartCoordinates A (f.frameHom (({j, l} : Finset MaximalChart).inf U)) (ω j l) z -
    v • normalizationAnalyticCotangentChartCoordinates A (f.frameHom (({i, l} : Finset MaximalChart).inf U)) (ω i l) z +
    v • normalizationAnalyticCotangentChartCoordinates A (f.frameHom (({i, j} : Finset MaximalChart).inf U)) (ω i j) z =
      v • (0 : Ω) at hAt
  rw [hJL, ← hIL, ← hIJ] at hAt
  change toricAnalyticTransportCovector (twist a) i j (η j l) z - η i l z + η i j z = 0
  apply ContinuousLinearMap.ext
  intro t
  have ht := congrArg (fun L : Ω => L t) hAt
  simpa only [smul_apply, smul_eq_mul, zero_apply, mul_zero] using ht

set_option maxRecDepth 4096 in
set_option maxHeartbeats 24000000 in
set_option synthInstance.maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The quotient of an actual analytic cotangent character cocycle has
a regular analytic representative and a logarithmic vertex correction
supported only on its allowed branches. -/
theorem normalizationAnalyticCotangentCharacterCech_exists_regular_quotient
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3) (a : CoverCharacter) (ω : ModulePresheafCechOne P U)
    (hClosed : modulePresheafCechDifferentialOne P U ω = 0)
    (hEigen : ∀ i j g,
      (normalizationAnalyticCotangentCharacterDeck (complexCubeRootParameterOfPrimitive hξ) g).app
        (op (({i, j} : Finset MaximalChart).inf U)) (ω i j) = cubicDeckWeight ξ a g • ω i j) :
    ∃ (η v : MaximalChart → MaximalChart → V → Ω) (u : MaximalChart → Fin 4 → V → ℂ),
      (∀ i j, IsUnramifiedVertexCotangentQuotient i a (({i, j} : Finset MaximalChart).inf U) (ω i j) (η i j)) ∧
      (∀ i b, Differentiable ℂ (u i b)) ∧
      (∀ i b, cubicBranchWeight a b = 0 → u i b = 0) ∧
      (∀ i j, DifferentiableOn ℂ (v i j) (overlap i {i, j})) ∧
      (∀ i j l, EqOn (toricAnalyticCovectorCechDOne (twist a) v i j l) 0 (overlap i {i, j, l})) ∧
      ∀ i j, EqOn (η i j)
        (v i j + toricAnalyticCovectorCechDZero (twist a) (fun i => toricAnalyticLogCovectorOfResidues i (u i)) i j)
        (overlap i {i, j} ∩ toricAnalyticUnbranchedCoordinates i) := by
  classical
  let W := fun i j => ({i, j} : Finset MaximalChart).inf U
  have hPick (i j : MaximalChart) :
      ∃ η : V → Ω, IsUnramifiedVertexCotangentQuotient i a (W i j) (ω i j) η := by
    have hW : W i j ≤ U i := Finset.inf_le (show i ∈ ({i, j} : Finset MaximalChart) from by simp)
    obtain ⟨η, _, hη⟩ := normalizationAnalyticCotangentCharacter_exists_unramified_quotient
      hξ a (W i j) (i := i) hW (ω i j) (hEigen i j)
    exact ⟨η, hη⟩
  choose η hη using hPick
  have hLocal (i j : MaximalChart) (z : V) (hz : z ∈ overlap i {i, j}) :
      ∃ (O : Set V) (p : V → Ω) (r : Fin 4 → V → ℂ),
        IsOpen O ∧ z ∈ O ∧ O ⊆ overlap i {i, j} ∧ ToricAnalyticLogExpression i O (η i j) p r ∧
        ∀ b, cubicBranchWeight a b = 0 → r b = 0 := by
    have hzW : toricComplexVertexMap i z ∈ W i j :=
      (toricComplexVertexMap_mem_analyticCech_intersection i {i, j} z).mpr hz
    obtain ⟨O, p, r, hO, hzO, hMap, hp, hr, hZero, hE⟩ :=
      normalizationAnalyticCotangentCharacter_exists_local_branchResidues hξ a (W i j) (ω i j)
        (hEigen i j) i (η i j) (hη i j) z hzW
    exact ⟨O, p, r, hO, hzO, fun x hx =>
      (toricComplexVertexMap_mem_analyticCech_intersection i {i, j} x).mp (hMap hx),
      ⟨hp, hr, fun x hx => hE x hx.1
        ((toricComplexBranchComplement_chart i _ (toricComplexVertexMap_schemePoint i) x).mpr hx.2)⟩, hZero⟩
  have hExp (i j : MaximalChart) : ∃ (p : V → Ω) (r : Fin 4 → V → ℂ),
      ToricAnalyticLogExpression i (overlap i {i, j}) (η i j) p r :=
    toricAnalyticLogExpression_exists_on_intersection i {i, j} (η i j) (fun z hz => by
      obtain ⟨O, p, r, hO, hzO, hSub, hE, _⟩ := hLocal i j z hz
      exact ⟨O, p, r, hO, hzO, hSub, hE⟩)
  choose p r hE using hExp
  let B := Finset.univ.filter fun b : Fin 4 => cubicBranchWeight a b ≠ 0
  have hB (b : Fin 4) : b ∉ B ↔ cubicBranchWeight a b = 0 := by simp [B]
  have hR (b : Fin 4) (hb : (characterDegree a : ℤ) = 0 ∨ b ∉ B) (i j : MaximalChart) :
      EqOn (r i j b) 0 (toricAnalyticBranchOnIntersection b i {i, j}) := by
    have hWgt : cubicBranchWeight a b = 0 := by
      rcases hb with hZero | hAbsent
      · have ha : a = 0 := by
          by_contra ha
          rcases characterDegree_eq_one_or_two a ha with h | h <;> omega
        simp [ha, cubicBranchWeight]
      · exact (hB b).mp hAbsent
    intro z hz
    obtain ⟨O, q, s, hO, hzO, _, hQ, hZero⟩ := hLocal i j z hz.1
    exact ((hE i j).residue_eq (isOpen_puncturedCoordinates _) hO hQ b ⟨⟨hz.1, hzO⟩, hz.2⟩).trans
      (congrFun (hZero b hWgt) z)
  have hC := normalizationAnalyticCotangentCechQuotients_closed a ω hClosed η hη
  obtain ⟨u, v, hu, hSupport, hv, hClosedV, he⟩ :=
    toricAnalyticLogCechOne_exists_regular_representative_with_support (characterDegree a : ℤ)
      (Int.natCast_nonneg _) B η p r hE hC hR
  exact ⟨η, v, u, hη, hu, fun i b hb => hSupport i b ((hB b).mpr hb), hv, hClosedV, he⟩

end

end Uniruledness.AbelianCover
