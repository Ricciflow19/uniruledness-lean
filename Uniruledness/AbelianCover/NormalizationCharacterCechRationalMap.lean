import Uniruledness.AbelianCover.NormalizationCotangentRationalMap
import Uniruledness.AbelianCover.NormalizationCotangentCharacterPresheaf
import Uniruledness.AbelianCover.ExplicitToricKummerSmooth

/-!
# The rational embeddings of the character Čech terms
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite KaehlerDifferential Uniruledness.AppendixA
open scoped BigOperators

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance characterRationalIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private abbrev X := toricScheme K
private abbrev F := (X K).functionField
private abbrev L := KummerField (hBranchRatio K)
private abbrev f := toricStructureMap K
private abbrev U := toricCechChartOpen K

variable [CharZero (F K)]

local instance characterRationalGround : Algebra K (L K) :=
  normalizationFieldGroundAlgebra K (X K) (L K) (f K)

theorem toricCechIntersection_isAffine (J : Finset MaximalChart) (hJ : J.Nonempty) :
    IsAffineOpen (J.inf (U K)) := by
  let s := cechCommonFace J hJ
  rw [← cechFaceOpen_eq K J hJ, toricFaceOpen, Scheme.Hom.image_top_eq_opensRange]
  letI : IsOpenImmersion (toricFaceInclusion K s) := toricFaceInclusion_isOpenImmersion K s
  letI : IsAffine (faceScheme K s.val) :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (ChartRing K s.val))))
  exact isAffineOpen_opensRange (toricFaceInclusion K s)

private theorem characterCechInter_nonempty (J : Finset MaximalChart) (hJ : J.Nonempty) :
    Nonempty ((J.inf (U K) : (X K).Opens) : Type u) := by
  let s := cechCommonFace J hJ
  rw [← cechFaceOpen_eq K J hJ]
  letI : IsIntegral (faceScheme K s.val) := faceScheme_isIntegral K s.val
  obtain ⟨x⟩ : Nonempty (faceScheme K s.val) := inferInstance
  exact ⟨⟨toricFaceInclusion K s x, ⟨x, trivial, rfl⟩⟩⟩

private abbrev characterInclusion {ξ : K} (hξ : IsPrimitiveRoot ξ 3) (a : CoverCharacter) :=
  simultaneousEigenPresheafInclusion (normalizationCotangentPresheafOnBase K)
    (normalizationCotangentCharacterDeck K hξ)
    (fun g => ξ ^ (∑ j : Fin 3, a j * g j).val)

set_option maxHeartbeats 4900000 in
set_option backward.isDefEq.respectTransparency false in
/-- A regular form in a character summand can be read in the single
rational differential module of the cover. -/
def normalizationCharacterCechRationalMap {ξ : K} (hξ : IsPrimitiveRoot ξ 3) (a : CoverCharacter)
    (J : Finset MaximalChart) (hJ : J.Nonempty) :
    ModulePresheafCechSection (normalizationCotangentCharacterPresheaf K hξ a) (U K) J →ₗ[K] Ω[L K⁄K] := by
  letI := characterCechInter_nonempty K J hJ
  exact (normalizationCotangentRationalMap K (X K) (L K) (f K) (J.inf (U K))).comp
    (((characterInclusion K hξ a).app (op (J.inf (U K)))).hom)

set_option maxHeartbeats 6400000 in
set_option backward.isDefEq.respectTransparency false in
theorem normalizationCharacterCechRationalMap_injective {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    (a : CoverCharacter) (J : Finset MaximalChart) (hJ : J.Nonempty) :
    Function.Injective (normalizationCharacterCechRationalMap K hξ a J hJ) := by
  letI := characterCechInter_nonempty K J hJ
  let hζ := hξ.map_of_injective (hBranchGroundFieldMap K).injective
  letI : Smooth (fieldNormalizationMap (X K) (L K) ≫ f K) :=
    hBranchToricKummerCover_smooth K hζ
  exact (normalizationCotangentRationalMap_injective K (X K) (L K) (f K) _
    (toricCechIntersection_isAffine K J hJ)).comp Subtype.val_injective

set_option maxHeartbeats 6100000 in
set_option backward.isDefEq.respectTransparency false in
theorem normalizationCharacterCechRationalMap_restrict {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    (a : CoverCharacter) {J T : Finset MaximalChart} (h : J ⊆ T) (hJ : J.Nonempty) (hT : T.Nonempty)
    (x : ModulePresheafCechSection (normalizationCotangentCharacterPresheaf K hξ a) (U K) J) :
    normalizationCharacterCechRationalMap K hξ a T hT
      (modulePresheafCechRes (normalizationCotangentCharacterPresheaf K hξ a) (U K) h x) =
        normalizationCharacterCechRationalMap K hξ a J hJ x := by
  letI := characterCechInter_nonempty K J hJ
  letI := characterCechInter_nonempty K T hT
  let hInc : T.inf (U K) ≤ J.inf (U K) := cechOpen_le K h
  let ι := characterInclusion K hξ a
  let i := (homOfLE hInc).op
  have hNat := ConcreteCategory.congr_hom (ι.naturality i) x
  change ι.app _ ((normalizationCotangentCharacterPresheaf K hξ a).map i x) =
    (normalizationCotangentPresheafOnBase K).map i (ι.app _ x) at hNat
  change normalizationCotangentRationalMap K (X K) (L K) (f K) (T.inf (U K))
      (ι.app _ ((normalizationCotangentCharacterPresheaf K hξ a).map i x)) =
    normalizationCotangentRationalMap K (X K) (L K) (f K) (J.inf (U K)) (ι.app _ x)
  rw [hNat]
  exact normalizationCotangentRationalMap_restrict K (X K) (L K) (f K) _ _ hInc _

end

end Uniruledness.AbelianCover
