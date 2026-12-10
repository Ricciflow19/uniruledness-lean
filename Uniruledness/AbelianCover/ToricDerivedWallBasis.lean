import Uniruledness.AbelianCover.AffineCoverCotangentDerivedPullbackIndependence
import Uniruledness.AbelianCover.SimultaneousAffineLineTrivializations
import Uniruledness.AbelianCover.ToricDerivedChernWallCoordinates
import Uniruledness.AbelianCover.NormalizationCotangentDerivedCharacterDecomposition
import Uniruledness.AppendixA.ToricSeparated

/-!
# Wall coordinates on the first algebraic cotangent group of the toric base
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Uniruledness.AppendixA
open scoped BigOperators

universe u

noncomputable section

variable (K : Type u) [Field K]

local instance toricDerivedWallBasisHasExt (X : Scheme.{u}) : HasExt.{u} X.Modules :=
  hasExt_of_enoughInjectives X.Modules

private abbrev f := toricStructureMap K
private abbrev H := moduleHOne (schemeRelativeCotangentSheaf K (f K))

variable {I : Type} [DecidableEq I] [Fintype I] (U : I → (toricScheme K).Opens)
variable (hA : ∀ T : Finset I, T.Nonempty → IsAffineOpen (T.inf U)) (hU : iSup U = ⊤)

set_option maxHeartbeats 7600000 in
set_option backward.isDefEq.respectTransparency false in
theorem toricDerivedWallPairing_eq_of_covers
    {J : Type} [DecidableEq J] [Fintype J] (V : J → (toricScheme K).Opens)
    (hB : ∀ T : Finset J, T.Nonempty → IsAffineOpen (T.inf V)) (hV : iSup V = ⊤)
    (w : WallIndex) :
    toricDerivedWallPairing K U hA hU w = toricDerivedWallPairing K V hB hV w := by
  letI := schemeModuleGroundLinear K (f K)
  let c := wallCurveInclusion K w
  letI : IsClosedImmersion c := wallCurveInclusion_isClosedImmersion K w
  letI : IsSeparated (f K) := toricStructureMap_separated K
  letI := schemeModuleGroundLinear K (c ≫ f K)
  let t := wallDerivedCotangentTraceOfGround K w (c ≫ f K) rfl
  exact congrArg t.comp (affineCoverCotangentDerivedHOnePullback_eq_of_covers K (f K) c U V hA hB hU hV)

private def basisRay : Fin 3 → Ray := ![⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 8500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The geometric Chern classes of the three Cartier generators give
the standard coordinate vectors under the wall pairing map. -/
theorem toricDerivedWallCoordinates_surjective :
    Function.Surjective (toricDerivedWallCoordinates K U hA hU) := by
  classical
  letI := schemeModuleGroundLinear K (f K)
  letI : IsSeparated (f K) := toricStructureMap_separated K
  letI : CompactSpace (toricScheme K) := toricScheme_compactSpace K
  have hb (i : Fin 3) : ∃ b : ToricLineBundle K, b.coordinates = basisRay i := by
    obtain ⟨M, hq, hf, hp⟩ := exists_lineBundleCoordinates K (basisRay i)
    exact ⟨⟨M, hq, hf⟩, hp⟩
  choose b hb using hb
  obtain ⟨n, V, _, hV, hAff, _, hFrames⟩ := finiteAffineRefinement_trivializes U hU
    (fun i => (b i).toModule) (fun i => (b i).localFrames)
  let hB := isAffineOpen_finsetInf_of_separated (f K) V hAff
  let E (i : Fin 3) (j : Fin n) := Classical.choice (hFrames i j)
  let a (i : Fin 3) : H K := schemeLineFrameDerivedChernClass K (f K) (b i).toModule V hB hV
    (fun j => schemeLineFrameOfTrivialization _ (V j) (E i j))
  let T := toricDerivedWallCoordinates K U hA hU
  have hT (i : Fin 3) : T (a i) = Pi.single i (1 : K) := by
    have hCoord := toricDerivedWallCoordinates_chernClass K V hB hV (b i) (E i)
    have hEq : T = toricDerivedWallCoordinates K V hB hV := by
      apply LinearMap.ext
      intro x
      funext j
      exact DFunLike.congr_fun
        (toricDerivedWallPairing_eq_of_covers K U hA hU V hB hV (toricCoordinateWall j)) x
    rw [hEq]
    change toricDerivedWallCoordinates K V hB hV (a i) = _
    rw [show a i = schemeLineFrameDerivedChernClass K (f K) (b i).toModule V hB hV
      (fun j => schemeLineFrameOfTrivialization _ (V j) (E i j)) from rfl, hCoord, hb]
    funext j
    fin_cases i <;> fin_cases j <;> simp [basisRay, Pi.single, Function.update]
  intro v
  refine ⟨∑ i, v i • a i, ?_⟩
  change T (∑ i, v i • a i) = v
  simp only [map_sum, map_smul, hT]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne, Ne.symm hij]
  · simp

variable [CharZero K]

local instance toricDerivedWallBasisIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

/-- The three coordinate walls identify the first algebraic cotangent
cohomology of the toric base with a three-dimensional coordinate space. -/
def toricDerivedWallCoordinatesEquiv {ξ : K} (hξ : IsPrimitiveRoot ξ 3) :
    letI := schemeModuleGroundLinear K (f K)
    H K ≃ₗ[K] (Fin 3 → K) := by
  letI := schemeModuleGroundLinear K (f K)
  have hH := toricBaseCotangentDerivedHOne_finrank K hξ
  letI : FiniteDimensional K (H K) := FiniteDimensional.of_finrank_pos (hH.symm ▸ (by decide : 0 < 3))
  have hDim : Module.finrank K (H K) = Module.finrank K (Fin 3 → K) := by
    rw [hH, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  let T := toricDerivedWallCoordinates K U hA hU
  have hT : Function.Surjective T := toricDerivedWallCoordinates_surjective K U hA hU
  exact LinearEquiv.ofBijective T
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim).mpr hT, hT⟩

end

end Uniruledness.AbelianCover
