import Uniruledness.AbelianCover.BranchAlgebraRelabeling
import Uniruledness.AbelianCover.BranchNormalizationChart
import Uniruledness.AbelianCover.BranchProjectiveIncidenceScheme

/-!
# Projective embeddings on affine normalization charts
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

variable {R : Type u} [CommRing R]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 8500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Any branch section that is a unit can serve as the affine denominator
for a closed embedding of the actual character algebra in projective space. -/
theorem branchAlgebra_has_projectiveEmbedding_of_isUnit (s : Fin 4 → R) (b : Fin 4)
    (hb : IsUnit (s b)) :
    ∃ j : Spec (CommRingCat.of (BranchAlgebra s)) ⟶ branchProjectiveSpace R,
      IsClosedImmersion j ∧ j ≫ branchProjectiveStructureMap R =
        Spec.map (CommRingCat.ofHom (algebraMap R (BranchAlgebra s))) := by
  let π := Equiv.swap 3 b
  let t := s ∘ π
  have h : t 3 = (hb.unit : R) := by
    change s (Equiv.swap 3 b 3) = _
    rw [Equiv.swap_apply_left, IsUnit.unit_spec]
  obtain ⟨j, hJ, hj⟩ := branchAlgebra_has_projectiveEmbedding R t hb.unit h
  let e := branchAlgebraRelabelEquiv s π
  let i := (Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.symm.op).hom
  letI : IsIso i := (Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.symm.op).isIso_hom
  letI : IsClosedImmersion j := hJ
  refine ⟨i ≫ j, inferInstance, ?_⟩
  rw [Category.assoc, hj]
  change Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap R (BranchAlgebra t))) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext e.symm.commutes

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A normal character chart with one nonvanishing branch section embeds as
a closed subscheme of relative projective three-space over its affine base. -/
theorem branchNormalization_has_projectiveEmbedding (X : Scheme.{u}) [IsIntegral X]
    (L : Type u) [Field L] [Algebra X.functionField L]
    (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (s : Fin 4 → Γ(X, U)) [IsIntegrallyClosed (BranchAlgebra s)]
    (e : BranchAlgebra (algebraMap Γ(X, U) X.functionField ∘ s) ≃ₐ[X.functionField] L)
    (b : Fin 4) (hb : IsUnit (s b)) :
    ∃ j : ((fieldNormalizationMap X L) ⁻¹ᵁ U).toScheme ⟶ branchProjectiveSpace Γ(X, U),
      IsClosedImmersion j ∧ j ≫ branchProjectiveStructureMap Γ(X, U) =
        (fieldNormalizationMap X L ∣_ U) ≫ hU.isoSpec.hom := by
  obtain ⟨j, hJ, hj⟩ := branchAlgebra_has_projectiveEmbedding_of_isUnit s b hb
  let i := branchNormalizationChartIso X L U hU s e
  letI : IsClosedImmersion j := hJ
  refine ⟨i.hom ≫ j, inferInstance, ?_⟩
  rw [Category.assoc, hj]
  exact branchNormalizationChartIso_comp X L U hU s e

end

end Uniruledness.AbelianCover
