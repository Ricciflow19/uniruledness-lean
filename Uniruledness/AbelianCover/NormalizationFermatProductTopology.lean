import Uniruledness.AbelianCover.FermatPowerProjectiveTopology
import Uniruledness.AbelianCover.NormalizationComplexProjection

/-!
# Complex points of the projective normalization times a Fermat power
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits Uniruledness.AppendixA

noncomputable section

local instance productTopologyBaseIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance productTopologyBaseCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

private abbrev S := Spec (CommRingCat.of ℂ)
private abbrev Z := toricKummerCover ℂ (hBranchRatio ℂ)
private abbrev z := toricKummerCoverMap ℂ (hBranchRatio ℂ) ≫ toricStructureMap ℂ
private abbrev I := ToricHomogeneousIndex
private abbrev J := Fin 4

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The original complex normalization has a projective model whose
complex point topology is exactly its native manifold topology. -/
theorem normalization_has_analyticProjectiveModel :
    ∃ j : Z ⟶ polynomialProjectiveSpace (I × J) ℂ, IsClosedImmersion j ∧
      j ≫ polynomialProjectiveStructureMap (I × J) ℂ = z ∧
      Nonempty (projectiveComplexPointImage (I × J) j ≃ₜ normalizationComplexPoints) := by
  let p := polynomialProjectiveStructureMap I ℂ
  let q := polynomialProjectiveStructureMap J ℂ
  let y := normalizationComplexProjectiveEmbedding
  obtain ⟨s, hs, hCharts⟩ := segreProjective_exists ℂ
    (Classical.choice (inferInstance : Nonempty I)) (0 : J)
  letI : IsClosedImmersion s := segreProjective_isClosedImmersion ℂ s hCharts
  refine ⟨y ≫ s, inferInstance, ?_, ⟨(complexSegrePointImageHomeomorph y s hs hCharts).symm⟩⟩
  calc
    _ = (y ≫ pullback.fst p q) ≫ p := by simp only [Category.assoc, hs, p, q]
    _ = (toricKummerCoverMap ℂ (hBranchRatio ℂ) ≫ toricProjectiveEmbedding ℂ) ≫ p :=
      congrArg (fun f => f ≫ p) normalizationComplexProjectiveEmbedding_comp_fst
    _ = z := by
      rw [Category.assoc]
      exact congrArg (fun h => toricKummerCoverMap ℂ (hBranchRatio ℂ) ≫ h)
        (toricProjectiveEmbedding_comp_structureMap ℂ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 23000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The complex point topology of the actual projective example of
dimension `3 + (m + 1)` agrees with the manifold product topology
used by the Fermat translation metric. -/
theorem normalizationFermatProduct_has_analyticProjectiveModel (m : ℕ) :
    ∃ (K : Type) (f : Fintype K) (d : DecidableEq K) (_ : Nonempty K),
      letI := f
      letI := d
      ∃ e : pullback z (fermatPowerMap ℂ m) ⟶ polynomialProjectiveSpace K ℂ,
        IsClosedImmersion e ∧
        e ≫ polynomialProjectiveStructureMap K ℂ = pullback.fst z (fermatPowerMap ℂ m) ≫ z ∧
        Nonempty (projectiveComplexPointImage K e ≃ₜ
          normalizationComplexPoints × (Fin (m + 1) → fermatProjectiveComplexCurve)) := by
  obtain ⟨i, hI, hi, ⟨H⟩⟩ := normalization_has_analyticProjectiveModel
  letI : IsClosedImmersion i := hI
  obtain ⟨K, f, d, hNE, j, hJ, hj, ⟨G⟩⟩ := fermatPower_has_analyticProjectiveModel m
  letI : Fintype K := f
  letI : DecidableEq K := d
  letI : Nonempty K := hNE
  letI : IsClosedImmersion j := hJ
  obtain ⟨e, hE, he, ⟨F⟩⟩ := exists_complexProjectiveProductPointModel z (fermatPowerMap ℂ m) i j hi hj
  exact ⟨(I × J) × K, inferInstance, inferInstance, inferInstance, e, hE, he, ⟨F.trans (H.prodCongr G)⟩⟩

end

end Uniruledness.AbelianCover
