import Uniruledness.AbelianCover.NormalizationAnalyticCharacterCechZero

/-!
# Vanishing of holomorphic one-forms on the constructed normalization
-/

namespace Uniruledness.AbelianCover

open CategoryTheory Opposite Set TopologicalSpace Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints
private abbrev Y := toricComplexPoints
private abbrev f := normalizationComplexProjectionTopCat
private abbrev F := normalizationAnalyticCotangentSheaf.obj
private abbrev P := normalizationAnalyticCotangentDirectImage.obj
private abbrev U := toricAnalyticVertexOpen
private abbrev c (q : Z) := (normalizationComplexPoint_has_analyticChart q).choose.chart

private def globalRestriction (W : Opens Y) :
    P.obj (op ⊤) →ₗ[ℂ] P.obj (op W) :=
  (P.map (homOfLE (le_top : W ≤ ⊤)).op).hom

set_option backward.isDefEq.respectTransparency false in
private theorem globalRestriction_naturality {V W : Opens Y} (h : V ≤ W) (ω : P.obj (op ⊤)) :
    (P.map (homOfLE h).op) (globalRestriction W ω) = globalRestriction V ω := by
  unfold globalRestriction
  change (P.map (homOfLE h).op) ((P.map (homOfLE (le_top : W ≤ ⊤)).op) ω) = _
  rw [← ConcreteCategory.comp_apply, ← P.map_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem globalRestriction_sectionCongr {V W : Opens Y} (e : V = W)
    (ω : P.obj (op ⊤)) :
    modulePresheafSectionCongr F (congrArg f.frameHom e) (globalRestriction V ω) =
      globalRestriction W ω := by
  subst W
  rfl

set_option maxHeartbeats 12500000 in
set_option synthInstance.maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem normalizationAnalyticCotangentGlobalCharacter_eq_zero {ξ : ℂ}
    (hξ : IsPrimitiveRoot ξ 3) (a : CoverCharacter) (ω : P.obj (op ⊤))
    (hEigen : ∀ g, (normalizationAnalyticCotangentCharacterDeck (complexCubeRootParameterOfPrimitive hξ) g).app
      (op ⊤) ω = cubicDeckWeight ξ a g • ω) :
    ω = 0 := by
  let s (i : MaximalChart) := globalRestriction (U i) ω
  let τ := normalizationCotangentCechZeroOfVertexSections s
  have hτ (i : MaximalChart) : τ i = globalRestriction (({i} : Finset MaximalChart).inf U) ω :=
    globalRestriction_sectionCongr (Finset.inf_singleton (f := U) (b := i)).symm ω
  have hClosed : modulePresheafCechDifferentialZero P U τ = 0 := by
    funext i j
    let J : Finset MaximalChart := {i, j}
    let hᵢ : J.inf U ≤ ({i} : Finset MaximalChart).inf U := by rw [Finset.inf_singleton]; exact Finset.inf_le (by simp [J])
    let hⱼ : J.inf U ≤ ({j} : Finset MaximalChart).inf U := by rw [Finset.inf_singleton]; exact Finset.inf_le (by simp [J])
    change (P.map (homOfLE hⱼ).op) (τ j) - (P.map (homOfLE hᵢ).op) (τ i) = 0
    rw [hτ, hτ, globalRestriction_naturality, globalRestriction_naturality, sub_self]
  have hVertex (i : MaximalChart) (g : CoverCharacter) :
      (normalizationAnalyticCotangentCharacterDeck (complexCubeRootParameterOfPrimitive hξ) g).app
        (op (U i)) (s i) = cubicDeckWeight ξ a g • s i := by
    let θ := normalizationAnalyticCotangentCharacterDeck (complexCubeRootParameterOfPrimitive hξ) g
    have h := ConcreteCategory.congr_hom
      (θ.naturality (homOfLE (le_top : U i ≤ ⊤)).op) ω
    change θ.app (op (U i)) (s i) = _
    change θ.app (op (U i)) (s i) = globalRestriction (U i) (θ.app (op ⊤) ω) at h
    rw [h, hEigen g, map_smul]
  have hZero := normalizationAnalyticCotangentVertexCharacter_eq_zero hξ a s hClosed hVertex
  let W : Opens Z := f.frameHom ⊤
  apply normalizationAnalyticCotangentSection_eq_of_dense_charts W univ dense_univ
  intro q hq
  have hCover : normalizationComplexProjection q ∈ iSup U := by rw [toricAnalyticVertexOpen_iSup]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hCover
  let A := (normalizationComplexPoint_has_analyticChart q).choose
  have hA : q ∈ A.chart.source := (normalizationComplexPoint_has_analyticChart q).choose_spec
  have hV : A.chart q ∈ holomorphicCotangentExtraChartDomain A.chart (f.frameHom (U i)) := by
    refine ⟨A.chart.map_source hA, ?_⟩
    change normalizationComplexProjection (A.chart.symm (A.chart q)) ∈ U i
    rwa [A.chart.left_inv hA]
  let h := (OrderHom.ofClass f.frameHom).monotone (le_top : U i ≤ ⊤)
  refine ⟨A, ⟨hV.1, h hV.2⟩, hA, ?_⟩
  have hEval := normalizationAnalyticCotangentChartEvaluation_restrict A h (A.chart q) hV ω
  change normalizationAnalyticCotangentChartEvaluation A (f.frameHom (U i)) _ hV (s i) = _ at hEval
  rw [hZero i, map_zero] at hEval
  exact hEval.symm.trans (map_zero _).symm

set_option maxHeartbeats 11000000 in
set_option backward.isDefEq.respectTransparency false in
/-- There is no nonzero holomorphic one-form on the normalization. -/
theorem normalizationAnalyticCotangentGlobal_eq_zero (ω : P.obj (op ⊤)) : ω = 0 := by
  let hξ := Complex.isPrimitiveRoot_exp 3 (by decide)
  let e := complexCubeRootParameterOfPrimitive hξ
  obtain ⟨w, hw⟩ := (normalizationAnalyticCotangentCharacterAssembly_bijective e hξ (op ⊤)).surjective ω
  rw [← hw, modulePresheafFamilyAssembly, linearFamilyAssembly_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  exact normalizationAnalyticCotangentGlobalCharacter_eq_zero hξ a (w a).val (w a).property

end

end Uniruledness.AbelianCover
