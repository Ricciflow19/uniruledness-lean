import Uniruledness.AbelianCover.CotangentBasisAlgebraEquiv
import Uniruledness.AbelianCover.MixedChartCanonicalBaseBasis
import Uniruledness.AbelianCover.NormalizationMixedChart
import Uniruledness.AbelianCover.SchemeAffineChartSectionAlgebra

/-!
# A basis of actual cotangent sections on a transverse normalization chart
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory KaehlerDifferential Opposite Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] (X : Scheme.{u}) [IsIntegral X]
variable (L : Type u) [Field L] [Algebra X.functionField L]
variable (f : X ⟶ Spec (CommRingCat.of K)) (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U]
variable [Algebra K Γ(X, U)]

private abbrev p := fieldNormalizationMap X L
private abbrev g := p X L ≫ f
private abbrev A := Γ(X, U)
private abbrev V := p X L ⁻¹ᵁ U
private abbrev Sections := (normalizationSectionsOverBase K X L f).obj (op U)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 9700000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual cotangent sections on a transverse affine preimage
have a basis of three differentials, transported from its cubic chart model. -/
theorem branchNormalization_mixedChart_cotangent_basis
    (hf : hU.fromSpec ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K (A X U))))
    (s : Fin 4 → A X U)
    (χ : BranchAlgebra (algebraMap (A X U) X.functionField ∘ s) ≃ₐ[X.functionField] L)
    (π : Equiv.Perm (Fin 4)) (v : (A X U)ˣ) (hv : s (π 3) = (v : A X U))
    (r : Fin 3 → A X U) (B : Finset (Fin 3))
    (hr : ∀ i ∈ B, r i = branchLocalRatio (s ∘ π) v i)
    (hUnit : ∀ i ∉ B, IsUnit (branchLocalRatio (s ∘ π) v i))
    (h3 : IsUnit (3 : A X U)) [Etale (cubeChartCoordinateMap K (A X U) r)] :
    Nonempty (Module.Basis (Fin 3) (Sections K X L f U) Ω[Sections K X L f U⁄K]) := by
  let R := A X U
  let P := CubicRootAlgebra (branchLocalRatio (s ∘ π) v)
  let Z := fieldNormalization X L
  let t := Spec.map (CommRingCat.ofHom (algebraMap R P))
  letI : IsIntegral Z := fieldNormalization_isIntegral X L
  letI : IsDomain (BranchAlgebra s) := branchAlgebra_isDomain s χ
  letI : IsDomain P :=
    Function.Injective.isDomain (branchMixedModelEquiv s π v hv).symm.toRingHom
      (branchMixedModelEquiv s π v hv).symm.injective
  obtain ⟨j, hj⟩ := branchNormalization_hasMixedChart K X L U hU s χ π v hv r B hr hUnit h3
  let q := j.inv ≫ (V X L U).ι
  letI : IsOpenImmersion q := inferInstanceAs (IsOpenImmersion (j.inv ≫ (V X L U).ι))
  have hProj : j.hom ≫ t ≫ Spec.map (CommRingCat.ofHom (algebraMap K R)) =
      (p X L ∣_ U) ≫ U.ι ≫ f := by
    rw [← hf, ← Category.assoc, hj, Category.assoc, hU.isoSpec_hom_fromSpec_assoc]
  have hq : q ≫ g X L f = Spec.map (CommRingCat.ofHom (algebraMap K P)) := by
    change j.inv ≫ (V X L U).ι ≫ p X L ≫ f = _
    rw [← morphismRestrict_ι_assoc, ← hProj, j.inv_hom_id_assoc, ← Spec.map_comp]
    rfl
  have hV : q ''ᵁ ⊤ = V X L U := by
    rw [q.image_top_eq_opensRange]
    change (j.inv ≫ (V X L U).ι).opensRange = V X L U
    rw [Scheme.Hom.opensRange_comp_of_isIso, (V X L U).opensRange_ι]
  let e : P ≃ₐ[K] Sections K X L f U :=
    hV ▸ schemeAffineChartSectionAlgEquiv K (g X L f) (CommRingCat.of P) q hq
  obtain ⟨b, _⟩ := exists_etaleCoordinateDifferentialBasis K R r
  obtain ⟨c, _⟩ := mixedChartCotangent_cubed_determinant_in_base_basis K R s π v hv r B hr hUnit h3 b
  exact ⟨cotangentBasisOfAlgEquiv e c⟩

end

end Uniruledness.AbelianCover
