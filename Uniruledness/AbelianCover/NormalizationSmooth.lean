import Uniruledness.AbelianCover.NormalizationMixedChart

/-!
# Smoothness of the normalization from a cover by transverse branch charts
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory TopologicalSpace

noncomputable section

universe u

variable (k : Type u) [Field k]
variable (X : Scheme.{u}) [IsIntegral X] (L : Type u) [Field L] [Algebra X.functionField L]

/-- The algebra of an affine open induced by the given structure morphism. -/
def normalizationBaseChartAlgebra (p : X ⟶ Spec (CommRingCat.of k))
    {U : X.Opens} (hU : IsAffineOpen U) : Algebra k Γ(X, U) :=
  (Spec.preimage (hU.fromSpec ≫ p)).hom.toAlgebra

set_option maxHeartbeats 1000000 in
/-- Local data for the normalized branch model on an affine open. -/
structure TransverseBranchCoordinates (U : X.Opens) [Nonempty U] [Algebra k Γ(X, U)] where
  sections : Fin 4 → Γ(X, U)
  genericEquiv : BranchAlgebra (algebraMap Γ(X, U) X.functionField ∘ sections) ≃ₐ[X.functionField] L
  perm : Equiv.Perm (Fin 4)
  denominator : Γ(X, U)ˣ
  denominator_eq : sections (perm 3) = (denominator : Γ(X, U))
  coordinates : Fin 3 → Γ(X, U)
  branching : Finset (Fin 3)
  coordinates_eq : ∀ i ∈ branching, coordinates i = branchLocalRatio (sections ∘ perm) denominator i
  inactive_isUnit : ∀ i ∉ branching, IsUnit (branchLocalRatio (sections ∘ perm) denominator i)
  three_isUnit : IsUnit (3 : Γ(X, U))
  etale : Etale (cubeChartCoordinateMap k Γ(X, U) coordinates)

set_option backward.isDefEq.respectTransparency false in
/-- If the base admits an affine cover by transverse branch charts, the normalized
cover is smooth over the ground field. -/
theorem fieldNormalization_smooth_of_transverseCharts
    (p : X ⟶ Spec (CommRingCat.of k))
    {ι : Type*} (U : ι → X.Opens) (hCover : IsOpenCover U)
    (hAffine : ∀ i, IsAffineOpen (U i)) (hNonempty : ∀ i, Nonempty (U i))
    (charts : ∀ i, letI := hNonempty i
      letI := normalizationBaseChartAlgebra k X p (hAffine i)
      TransverseBranchCoordinates k X L (U i)) :
    Smooth (fieldNormalizationMap X L ≫ p) := by
  let n := fieldNormalizationMap X L
  let N := fieldNormalization X L
  let V (i : ι) := n ⁻¹ᵁ U i
  let D : N.OpenCover := N.openCoverOfIsOpenCover V (hCover.comap n.base.hom)
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth) D).mpr
  intro i
  change Smooth ((V i).ι ≫ n ≫ p)
  rw [← morphismRestrict_ι_assoc]
  let _ : Algebra k Γ(X, U i) := normalizationBaseChartAlgebra k X p (hAffine i)
  let _ : Nonempty (U i) := hNonempty i
  let c := charts i
  let _ := c.etale
  have hg : Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, U i))) = (hAffine i).fromSpec ≫ p :=
    Spec.map_preimage _
  have h := branchNormalization_mixedChart_smooth k X L (U i) (hAffine i) c.sections
    c.genericEquiv c.perm c.denominator c.denominator_eq c.coordinates c.branching
    c.coordinates_eq c.inactive_isUnit c.three_isUnit
  rwa [hg, (hAffine i).isoSpec_hom_fromSpec_assoc] at h

end

end Uniruledness.AbelianCover
