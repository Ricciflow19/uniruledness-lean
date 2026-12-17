import Uniruledness.AbelianCover.NormalizationCotangentChartEvaluation
import Uniruledness.AbelianCover.ToricAnalyticCovectorCocycle

/-!
# The Čech boundary of analytic vertex corrections in a projection chart
-/

namespace Uniruledness.AbelianCover

open CategoryTheory Opposite Set TopologicalSpace Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Ω := V →L[ℂ] ℂ
private abbrev Y := toricComplexPoints
private abbrev Z := normalizationComplexPoints
private abbrev f := normalizationComplexProjectionTopCat
private abbrev F := normalizationAnalyticCotangentSheaf.obj
private abbrev P := normalizationAnalyticCotangentDirectImage.obj
private abbrev U := toricAnalyticVertexOpen
private abbrev c (q : Z) := (normalizationComplexPoint_has_analyticChart q).choose.chart
private abbrev overlap (i : MaximalChart) (J : Finset MaximalChart) :=
  puncturedCoordinates (toricCechPuncturedCoordinates i J)

def normalizationCotangentCechZeroOfVertexSections
    (s : ∀ i : MaximalChart, holomorphicCotangentSections c (f.frameHom (U i))) :
    ModulePresheafCechZero P U :=
  fun i => modulePresheafSectionCongr F (congrArg f.frameHom (Finset.inf_singleton (f := U) (b := i)).symm) (s i)

set_option maxHeartbeats 7000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem vertexSection_restrict {U₀ U₁ W : Opens Z} (e : U₀ = U₁)
    (h₀ : W ≤ U₀) (h₁ : W ≤ U₁) (s : holomorphicCotangentSections c U₀) :
    holomorphicCotangentRestrict c h₁ (modulePresheafSectionCongr F e s) =
      holomorphicCotangentRestrict c h₀ s := by
  subst U₁
  rfl

set_option maxHeartbeats 13000000 in
set_option synthInstance.maxHeartbeats 350000 in
set_option backward.isDefEq.respectTransparency false in
theorem normalizationCotangentCechVertexBoundary_quotient
    (a : CoverCharacter)
    (s : ∀ i : MaximalChart, holomorphicCotangentSections c (f.frameHom (U i)))
    (ρ : MaximalChart → V → Ω)
    (hρ : ∀ i, IsUnramifiedVertexCotangentQuotient i a (U i) (s i) (ρ i))
    (i j : MaximalChart) (z : V)
    (hz : z ∈ overlap i {i, j} ∩ toricAnalyticUnbranchedCoordinates i)
    (A : NormalizationComplexAnalyticChart) (hIndex : A.baseIndex = i)
    (hCoord : ∀ q ∈ A.chart.source, normalizationProjectionInVertex i q = A.chart q)
    (hZ : normalizationComplexProjection (A.chart.symm z) = toricComplexVertexMap i z)
    (hA : z ∈ holomorphicCotangentExtraChartDomain A.chart (f.frameHom (({i, j} : Finset MaximalChart).inf U))) :
    (normalizationVertexCharacterFrameValue i z (A.chart.symm z) hZ a)⁻¹ •
      normalizationAnalyticCotangentChartEvaluation A (f.frameHom (({i, j} : Finset MaximalChart).inf U)) z hA
        (modulePresheafCechDifferentialZero P U (normalizationCotangentCechZeroOfVertexSections s) i j) =
      toricAnalyticCovectorCechDZero (branchCharacterDivisor a) ρ i j z := by
  let J : Finset MaximalChart := {i, j}
  let W := J.inf U
  let hᵢ : W ≤ U i := Finset.inf_le (by simp [J])
  let hⱼ : W ≤ U j := Finset.inf_le (by simp [J])
  let rᵢ := (OrderHom.ofClass f.frameHom).monotone hᵢ
  let rⱼ := (OrderHom.ofClass f.frameHom).monotone hⱼ
  let hᵢ' : W ≤ ({i} : Finset MaximalChart).inf U := by rwa [Finset.inf_singleton]
  let hⱼ' : W ≤ ({j} : Finset MaximalChart).inf U := by rwa [Finset.inf_singleton]
  let rᵢ' := (OrderHom.ofClass f.frameHom).monotone hᵢ'
  let rⱼ' := (OrderHom.ofClass f.frameHom).monotone hⱼ'
  let φ := (normalizationVertexCharacterFrameValue i z (A.chart.symm z) hZ a)⁻¹
  let E := normalizationAnalyticCotangentChartEvaluation A (f.frameHom W) z hA
  have hW : toricComplexVertexMap i z ∈ W :=
    (toricComplexVertexMap_mem_analyticCech_intersection i J z).mpr hz.1
  have hUnram := (toricComplexBranchComplement_chart i _ (toricComplexVertexMap_schemePoint i) z).mpr hz.2
  have he : modulePresheafCechDifferentialZero P U (normalizationCotangentCechZeroOfVertexSections s) i j =
      holomorphicCotangentRestrict c rⱼ (s j) - holomorphicCotangentRestrict c rᵢ (s i) := by
    change holomorphicCotangentRestrict c rⱼ'
        (modulePresheafSectionCongr F (congrArg f.frameHom (Finset.inf_singleton (f := U) (b := j)).symm) (s j)) -
      holomorphicCotangentRestrict c rᵢ'
        (modulePresheafSectionCongr F (congrArg f.frameHom (Finset.inf_singleton (f := U) (b := i)).symm) (s i)) = _
    exact congrArg₂ (fun x y : holomorphicCotangentSections c (f.frameHom W) => x - y)
      (vertexSection_restrict _ rⱼ rⱼ' (s j)) (vertexSection_restrict _ rᵢ rᵢ' (s i))
  change φ • E _ = _
  rw [he]
  let sⱼ := holomorphicCotangentRestrict c rⱼ (s j)
  let sᵢ := holomorphicCotangentRestrict c rᵢ (s i)
  have hSplit : φ • E (sⱼ - sᵢ) = φ • E sⱼ - φ • E sᵢ :=
    (congrArg (φ • ·) (E.map_sub sⱼ sᵢ)).trans (smul_sub _ _ _)
  have atVertex (k : MaximalChart) (h : f.frameHom W ≤ f.frameHom (U k)) :
      E (holomorphicCotangentRestrict c h (s k)) =
        normalizationAnalyticCotangentChartCoordinates A (f.frameHom (U k)) (s k) z :=
    (normalizationAnalyticCotangentChartEvaluation_restrict A h z hA (s k)).trans
      (normalizationAnalyticCotangentChartEvaluation_apply _ _ _ _ _)
  have hI := hρ i A hCoord z ⟨hᵢ hW, hUnram⟩ hA.1 hZ
  have hJ := (hρ j).transport_evaluate a (U j) (s j) i j J (by simp [J]) z hz
    (hⱼ hW) A hIndex hCoord hA.1 hZ
  exact hSplit.trans (congrArg₂ (fun u v : Ω => φ • u - φ • v)
    (atVertex j rⱼ) (atVertex i rᵢ) |>.trans (by
      change φ • normalizationAnalyticCotangentChartCoordinates A _ (s j) z -
        φ • normalizationAnalyticCotangentChartCoordinates A _ (s i) z = _
      rw [← hI, hJ, branchCharacterDivisor_eq_lift]
      rfl))

end

end Uniruledness.AbelianCover
