import Uniruledness.AbelianCover.NormalizationAnalyticVertexProjection
import Uniruledness.AbelianCover.AnalyticCubicWeightedDLog

/-!
# Holomorphic local pullback of weighted branch differentials
-/

namespace Uniruledness.AbelianCover

open Filter Set TopologicalSpace Uniruledness.AppendixA
open scoped Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints
private abbrev Ω := V →L[ℂ] ℂ
private abbrev c (p : Z) := (normalizationComplexPoint_has_analyticChart p).choose.chart
private abbrev f := normalizationComplexProjectionTopCat
private abbrev U (i : MaximalChart) := f.frameHom (toricAnalyticVertexOpen i)

/-- The holomorphic scalar character frame on a vertex preimage. -/
def normalizationVertexCharacterFunction (i : MaximalChart) (a : CoverCharacter) :
    holomorphicFunctions c (U i) :=
  normalizationAnalyticFunctionVertexAssembly i a (toricAnalyticVertexOpen i) le_rfl
    (fun _ => 1) (differentiableOn_const _)

/-- The scalar character frame in a local normalization chart. -/
def normalizationVertexCharacterFunctionInChart (i : MaximalChart) (a : CoverCharacter)
    (A : NormalizationComplexAnalyticChart) : V → ℂ :=
  normalizationAnalyticFunctionInChart A (U i) (normalizationVertexCharacterFunction i a)

set_option backward.isDefEq.respectTransparency false in
theorem normalizationVertexCharacterFunctionInChart_apply
    (i : MaximalChart) (a : CoverCharacter) (A : NormalizationComplexAnalyticChart)
    (x z : V) (hx : x ∈ holomorphicCotangentExtraChartDomain A.chart (U i))
    (h : normalizationComplexProjection (A.chart.symm x) = toricComplexVertexMap i z) :
    normalizationVertexCharacterFunctionInChart i a A x =
      normalizationVertexCharacterFrameValue i z (A.chart.symm x) h a := by
  let F := normalizationVertexCharacterFunction i a
  change normalizationAnalyticFunctionInChart A (U i) F x = _
  rw [show normalizationAnalyticFunctionInChart A (U i) F x = F.val ⟨A.chart.symm x, hx.2⟩ from
    holomorphicFunctionInChart_apply (fun _ : Unit => A.chart) F.val () x hx]
  exact (normalizationAnalyticFunctionVertexAssembly_apply i a _ le_rfl _ _ z
    ⟨A.chart.symm x, hx.2⟩ h).trans (mul_one _)

/-- The weighted branch logarithmic differential in a local chart,
on the part where the branch equation is nonzero. -/
def normalizationWeightedBranchDLogInChart (i : MaximalChart) (a : CoverCharacter) (b : Fin 4)
    (A : NormalizationComplexAnalyticChart) (x : V) : Ω :=
  let β := toricAnalyticBranchCoefficient b i ∘ normalizationProjectionInVertex i ∘ A.chart.symm
  (normalizationVertexCharacterFunctionInChart i a A x / β x) • fderiv ℂ β x

set_option maxRecDepth 4096 in
set_option maxHeartbeats 26000000 in
set_option backward.isDefEq.respectTransparency false in
/-- At every point above the vertex, an allowed branch differential,
multiplied by its character frame, has a holomorphic local extension
in a mixed cubic normalization chart. -/
theorem normalizationWeightedBranchDLog_exists_local_extension
    (i : MaximalChart) (a : CoverCharacter) (b : Fin 4) (ha : cubicBranchWeight a b ≠ 0)
    (q : Z) (hq : q ∈ U i) :
    ∃ (A : NormalizationComplexAnalyticChart) (W : Set V) (g : V → Ω),
      q ∈ A.chart.source ∧ IsOpen W ∧ A.chart q ∈ W ∧
      W ⊆ holomorphicCotangentExtraChartDomain A.chart (U i) ∧ DifferentiableOn ℂ g W ∧
      EqOn g (normalizationWeightedBranchDLogInChart i a b A)
        (W ∩ {x | toricAnalyticBranchCoefficient b i (normalizationProjectionInVertex i (A.chart.symm x)) ≠ 0}) := by
  obtain ⟨B, e, A, hA, he, hB, hPivot, hBranch, hProj, hScale, hRoots, hSol⟩ :=
    normalizationComplexPoint_has_analyticChart_with_baseProjection_and_diagonalEncoding_and_equations q
  let x := A.chart q
  let P₀ := fun y : V => (A.decode y).1
  let P := normalizationProjectionInVertex i ∘ A.chart.symm
  let D := holomorphicCotangentExtraChartDomain A.chart (U i)
  let β := toricAnalyticBranchCoefficient b i ∘ P
  let φ := normalizationVertexCharacterFunctionInChart i a A
  have hD : IsOpen D := A.chart.symm.continuousOn.isOpen_inter_preimage A.chart.open_target (U i).isOpen
  have hxD : x ∈ D := by
    refine ⟨A.chart.map_source hA, ?_⟩
    change A.chart.symm (A.chart q) ∈ U i
    rwa [A.chart.left_inv hA]
  have hB₀ (y : V) (hy : y ∈ D) : normalizationComplexProjection (A.chart.symm y) =
      toricComplexVertexMap A.baseIndex (P₀ y) := by
    rw [A.base_coordinate y hy.1, normalizationChart_baseChart_eq_vertexMap]
  have hB₁ (y : V) (hy : y ∈ D) : normalizationComplexProjection (A.chart.symm y) =
      toricComplexVertexMap i (P y) :=
    ((toricComplexVertexChart i).left_inv hy.2).symm
  have hφ : DifferentiableOn ℂ φ D :=
    normalizationAnalyticFunctionInChart_differentiableOn A (U i) (normalizationVertexCharacterFunction i a)
  have hPag (y : V) (hy : y ∈ D) : AnalyticAt ℂ P y :=
    normalizationProjectionInVertex_chart_analyticAt A i y hy.1 hy.2
  have hβ (y : V) (hy : y ∈ D) : AnalyticAt ℂ β y :=
    (complexPolynomial_analyticAt (hBranchPolynomialSection ℂ i b) (P y)).comp (hPag y hy)
  by_cases hb : β x = 0
  · let M := toricComplexBranchFrameChange i A.baseIndex ∘ P
    have hM (y : V) (hy : y ∈ D) : AnalyticAt ℂ M y ∧ M y ≠ 0 ∧
        ∀ k, toricAnalyticBranchCoefficient k i (P y) = M y * toricAnalyticBranchCoefficient k A.baseIndex (P₀ y) := by
      have hPair := (hB₁ y hy).symm.trans (hB₀ y hy)
      obtain ⟨hA', hNZ, hC⟩ := toricComplexBranchFrameChange_spec i A.baseIndex (P y) (P₀ y) hPair
      exact ⟨hA'.comp (hPag y hy), hNZ, hC⟩
    have hb₀ : toricAnalyticBranchCoefficient b A.baseIndex (P₀ x) = 0 := by
      have he := (hM x hxD).2.2 b
      change toricAnalyticBranchCoefficient b i (P x) = 0 at hb
      rw [hb] at he
      exact (mul_eq_zero.mp he.symm).resolve_left (hM x hxD).2.1
    have hLast : A.radicalOrder.symm b ≠ Fin.last 3 := by
      intro hl
      have hAt : b = A.radicalOrder 3 :=
        (A.radicalOrder.apply_symm_apply b).symm.trans (congrArg A.radicalOrder hl)
      rw [hAt] at hb₀
      exact hPivot hb₀
    obtain ⟨j, hj⟩ := Fin.eq_castSucc_of_ne_last hLast
    have hjb : A.radicalOrder j.castSucc = b := (congrArg A.radicalOrder hj).trans
      (A.radicalOrder.apply_symm_apply b)
    have hjB : j ∈ B := (hB j).mpr (by rw [hjb]; exact hb₀)
    let w := fun j : Fin 3 => (cubicBranchWeight a (A.radicalOrder j.castSucc) : ℕ)
    have hw : 0 < w j := by
      change 0 < (cubicBranchWeight a (A.radicalOrder j.castSucc) : ℕ)
      rw [hjb]
      exact Nat.pos_of_ne_zero (fun h => ha (Fin.ext h))
    obtain ⟨v, hv, _, hFrame⟩ := A.vertexCharacterFrame_unit B e hScale hxD.1 hBranch hProj hSol
      (fun k hk h => hk ((hRoots k).mp h)) i (P x) (hB₁ x hxD) a
    let v' := v ∘ P₀
    have hP₀ : AnalyticAt ℂ P₀ x := analyticAt_fst.comp (A.decode_analytic x hxD.1)
    have hv' : AnalyticAt ℂ v' x := hv.comp (f := P₀) hP₀
    have hNear : ∀ᶠ y in 𝓝 x, y ∈ D ∧
        e (P₀ y) = mixedCubicBaseCoordinates B y ∧ AnalyticAt ℂ v' y ∧
        φ y = (∏ k ∈ B, y k ^ w k) * v' y := by
      filter_upwards [hD.eventually_mem hxD, hProj, hv'.eventually_analyticAt, hFrame] with y hy hp hvA hf
      obtain ⟨hF, hVal⟩ := hf
      have hEval := normalizationVertexCharacterFunctionInChart_apply i a A y _ hy hF
      exact ⟨hy, hp, hvA, hEval.trans hVal⟩
    obtain ⟨W, hW, hOpen, hxW⟩ := _root_.mem_nhds_iff.mp hNear
    let u := fun y => (∏ k ∈ B.erase j, y k ^ w k) * v' y
    have hu : DifferentiableOn ℂ u W := by
      apply DifferentiableOn.fun_mul
      · intro y _
        exact ((B.erase j).analyticAt_fun_prod (fun k _ =>
          ((ContinuousLinearMap.proj k : V →L[ℂ] ℂ).analyticAt y).pow (w k))).differentiableAt.differentiableWithinAt
      · exact fun y hy => (hW hy).2.2.1.differentiableAt.differentiableWithinAt
    have hφW : EqOn φ (fun y => y j ^ w j * u y) W := by
      intro y hy
      rw [(hW hy).2.2.2]
      change (∏ k ∈ B, y k ^ w k) * v' y = y j ^ w j * ((∏ k ∈ B.erase j, y k ^ w k) * v' y)
      rw [← Finset.prod_erase_mul _ _ hjB, mul_left_comm, mul_assoc]
    have hβW : EqOn β (fun y => M y * y j ^ 3) W := by
      intro y hy
      change toricAnalyticBranchCoefficient b i (P y) = _
      rw [(hM y (hW hy).1).2.2 b, ← hjb]
      change M y * MvPolynomial.aeval (P₀ y)
        (hBranchPolynomialSection ℂ A.baseIndex (A.radicalOrder j.castSucc)) = _
      rw [← hBranch j hjB]
      congr 1
      have he' := congrFun (hW hy).2.1 j
      simpa only [mixedCubicBaseCoordinates, hjB, ↓reduceIte] using he'
    obtain ⟨g, hg, hG⟩ := exists_holomorphic_weighted_cubicDLog W hOpen j (w j) hw β M φ u
      (fun y hy => ⟨(hM y (hW hy).1).1, (hM y (hW hy).1).2.1⟩) hu hβW hφW
    exact ⟨A, W, g, hA, hOpen, hxW, fun _ hy => (hW hy).1, hg, fun _ hy => hG _ hy.1 hy.2⟩
  · let W := D ∩ {y | β y ≠ 0}
    have hW : IsOpen W := by
      have he : ContinuousOn β D := fun y hy => (hβ y hy).continuousAt.continuousWithinAt
      exact he.isOpen_inter_preimage hD isOpen_compl_singleton
    have hG : DifferentiableOn ℂ (normalizationWeightedBranchDLogInChart i a b A) W := by
      change DifferentiableOn ℂ (fun y => (φ y / β y) • fderiv ℂ β y) W
      apply DifferentiableOn.fun_smul
      · simp only [div_eq_mul_inv]
        exact (hφ.mono inter_subset_left).fun_mul
          (fun y hy => ((hβ y hy.1).inv hy.2).differentiableAt.differentiableWithinAt)
      · exact fun y hy => (hβ y hy.1).fderiv.differentiableAt.differentiableWithinAt
    exact ⟨A, W, _, hA, hW, ⟨hxD, hb⟩, inter_subset_left, hG, fun _ _ => rfl⟩

end

end Uniruledness.AbelianCover
