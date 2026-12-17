import Uniruledness.AbelianCover.NormalizationAnalyticCotangentProjectorSections
import Uniruledness.AbelianCover.NormalizationAnalyticFunctionVertexAcyclic

/-!
# Degree-one acyclicity of the actual analytic cotangent vertex opens
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
  Uniruledness.AppendixA
open scoped LinearAlgebra.Projectivization

noncomputable section

local instance : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance : CharZero (toricScheme ℂ).functionField := hBranchToricFunctionField_charZero ℂ
local instance vertexAcyclicHasExt (T : TopCat.{0}) :
    HasExt.{0} (TopCat.Sheaf (ModuleCat ℂ) T) :=
  hasExt_of_enoughInjectives _
local instance (J : Type) [Fintype J] : T2Space (ℙ ℂ (J → ℂ)) :=
  complexProjectivization_t2Space J

private abbrev Z := normalizationComplexPoints
private abbrev Y := toricComplexPoints
private abbrev f := normalizationComplexProjectionTopCat
private abbrev p := toricKummerCoverMap ℂ (hBranchRatio ℂ)
private abbrev F := normalizationAnalyticCotangentSheaf
private abbrev P := normalizationAnalyticCotangentDirectImage
private abbrev G := normalizationAnalyticFunctionDirectImage
private abbrev c (q : Z) := (normalizationComplexPoint_has_analyticChart q).choose.chart

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 3072 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual analytic cotangent direct image has Čech degree-one
primitives on every point-indexed cover of a toric vertex. -/
theorem normalizationAnalyticCotangentDirectImage_hasCechOnePrimitivesOn_vertex
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3) (i : MaximalChart) :
    TopologicalModuleHasCechOnePrimitivesOn P (toricAnalyticVertexOpen i) := by
  let U := toricCechChartOpen ℂ i
  let W := toricAnalyticVertexOpen i
  let V := p ⁻¹ᵁ U
  letI : IsOpenImmersion (maximalChartInclusion ℂ i) := maximalChartInclusion_isOpenImmersion ℂ i
  letI : IsAffine (faceScheme ℂ (chartFacets i)) := inferInstanceAs (IsAffine (Spec _))
  have hU : IsAffineOpen U := isAffineOpen_opensRange (maximalChartInclusion ℂ i)
  have hV : IsAffineOpen V := hU.preimage p
  letI : Nonempty U := by
    letI : IsIntegral (faceScheme ℂ (chartFacets i)) := faceScheme_isIntegral ℂ (chartFacets i)
    obtain ⟨q⟩ : Nonempty (faceScheme ℂ (chartFacets i)) := inferInstance
    exact ⟨⟨maximalChartInclusion ℂ i q, ⟨q, rfl⟩⟩⟩
  obtain ⟨m, l, r, hs, ht⟩ := normalizationAffineCotangent_retract_with_trace_three ℂ U hU
    (hξ.map_of_injective (hBranchGroundFieldMap ℂ).injective)
  let D : NormalizationCotangentProjectorData V := ⟨m, l, r, hs, ht⟩
  have hW : normalizationComplexOpen V = f.frameHom W := normalizationToricAnalyticOpen_eq_vertexPreimage i
  have hMono : Monotone f.frameHom := fun _ _ h _ hx => h hx
  have hSub (A : Opens Y) (h : A ≤ W) : f.frameHom A ≤ normalizationComplexOpen V :=
    hW.symm ▸ hMono h
  let u (k : Fin m) (A : Opens Y) (h : A ≤ W) : P.obj.obj (op A) →ₗ[ℂ] G.obj.obj (op A) :=
    D.toFunction hV (hSub A h) k
  let v (k : Fin m) (A : Opens Y) (h : A ≤ W) : G.obj.obj (op A) →ₗ[ℂ] P.obj.obj (op A) :=
    D.fromFunction hV (hSub A h) k
  apply topologicalModule_hasCechOnePrimitivesOn_of_local_finite_retract
    (normalizationAnalyticFunctionDirectImage_hasCechOnePrimitivesOn_vertex hξ i) u v
  · intro k A B h hB b
    exact D.toFunction_restrict hV (hMono h) (hSub B hB) k b
  · intro k A B h hB a
    exact D.fromFunction_restrict hV (hMono h) (hSub B hB) k a
  · intro A hA b
    exact D.sum_fromFunction_toFunction hV (hSub A hA) b

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 3072 in
set_option backward.isDefEq.respectTransparency false in
/-- The injective quotient sections used in the derived comparison lift
on each of the actual complex normalization vertex opens. -/
theorem normalizationAnalyticCotangent_injectiveQuotient_sections_lift
    (i : MaximalChart) :
    Function.Surjective ((cokernel.π (Injective.ι F)).hom.app (op (normalizationToricAnalyticOpen i))) := by
  let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι F))
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
  have hPush := closedFiniteModuleSheafPushforward_shortExact (R := ℂ) f
    normalizationComplexProjection_isClosedMap normalizationComplexProjection_finite_fiber S hS
  have hLift := topologicalModule_sections_surjective_of_cechOnePrimitivesOn hPush
    (normalizationAnalyticCotangentDirectImage_hasCechOnePrimitivesOn_vertex
      (Complex.isPrimitiveRoot_exp 3 (by decide)) i)
  rw [normalizationToricAnalyticOpen_eq_vertexPreimage]
  exact hLift

/-- Vertex acyclicity leaves only the comparison of global Čech
classes in the surjectivity of derived analytification. -/
theorem normalizationCotangentDerivedHOneAnalytification_surjective_of_regularCech
    (hCech : Function.Surjective normalizationToricPreimageCechAnalytification) :
    Function.Surjective normalizationCotangentDerivedHOneAnalytification :=
  normalizationCotangentDerivedHOneAnalytification_surjective_of_cech hCech
    normalizationAnalyticCotangent_injectiveQuotient_sections_lift

end

end Uniruledness.AbelianCover
