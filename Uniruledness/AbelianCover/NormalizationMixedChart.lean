import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Uniruledness.AbelianCover.BranchAlgebraRelabeling
import Uniruledness.AbelianCover.BranchNormalizationChart
import Uniruledness.AbelianCover.BranchTripleChart
import Uniruledness.AbelianCover.EtaleSpectrumNormal
import Uniruledness.AbelianCover.MixedBranchSmooth

/-!
# Normalization charts for transverse branching
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

variable {A : Type u} [CommRing A]

private def cubeChartAllRootsEquiv (a : Fin 3 → A) :
    CubeChartEquationAlgebra a Finset.univ ≃ₐ[A] CubicRootAlgebra a := by
  have h : cubeChartRelation a Finset.univ = cubicRootRelation a :=
    funext (cubeChartRelation_univ a)
  exact Ideal.quotientEquivAlgOfEq A (congrArg (fun f => Ideal.span (Set.range f)) h)

/-- The cubic model with any invertible branch section as denominator. -/
def branchMixedModelEquiv (s : Fin 4 → A) (π : Equiv.Perm (Fin 4))
    (v : Aˣ) (hv : s (π 3) = (v : A)) :
    BranchAlgebra s ≃ₐ[A] CubicRootAlgebra (branchLocalRatio (s ∘ π) v) :=
  (branchCubicQuotientRelabelEquiv s π v hv).symm.trans
    ((branchCubicCoordinateEquiv (s ∘ π) v hv).trans (cubeChartAllRootsEquiv _))

variable (k : Type u) [Field k] [Algebra k A]

/-- A domain character model on a transverse branch chart is normal. -/
theorem branchMixedModel_normal (s : Fin 4 → A) [IsDomain (BranchAlgebra s)]
    (π : Equiv.Perm (Fin 4)) (v : Aˣ) (hv : s (π 3) = (v : A))
    (r : Fin 3 → A) (B : Finset (Fin 3))
    (hr : ∀ i ∈ B, r i = branchLocalRatio (s ∘ π) v i)
    (hUnit : ∀ i ∉ B, IsUnit (branchLocalRatio (s ∘ π) v i))
    (h3 : IsUnit (3 : A)) [Etale (cubeChartCoordinateMap k A r)] :
    IsIntegrallyClosed (BranchAlgebra s) := by
  let a := branchLocalRatio (s ∘ π) v
  let P := CubicRootAlgebra a
  let e : BranchAlgebra s ≃ₐ[A] P := branchMixedModelEquiv s π v hv
  let _ : IsDomain P := Function.Injective.isDomain e.symm.toRingHom e.symm.injective
  let f := mixedChartToAffineSpace k A a r B hr
  let _ : Etale f := mixedChartToAffineSpace_etale k A a r B hr hUnit h3
  let _ : IsIntegrallyClosed P := etale_spectrum_isIntegrallyClosed (CubeChartRing k) P f
  exact IsIntegrallyClosed.of_equiv e.symm.toRingEquiv

variable (X : Scheme.{u}) [IsIntegral X] (L : Type u) [Field L] [Algebra X.functionField L]

/-- Under the transverse branch coordinate hypotheses, the full cubic model identifies
with the normalization over the affine open and commutes with its projection. -/
theorem branchNormalization_hasMixedChart (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U]
    [Algebra k Γ(X, U)] (s : Fin 4 → Γ(X, U))
    (e : BranchAlgebra (algebraMap Γ(X, U) X.functionField ∘ s) ≃ₐ[X.functionField] L)
    (π : Equiv.Perm (Fin 4)) (v : Γ(X, U)ˣ) (hv : s (π 3) = (v : Γ(X, U)))
    (r : Fin 3 → Γ(X, U)) (B : Finset (Fin 3))
    (hr : ∀ i ∈ B, r i = branchLocalRatio (s ∘ π) v i)
    (hUnit : ∀ i ∉ B, IsUnit (branchLocalRatio (s ∘ π) v i))
    (h3 : IsUnit (3 : Γ(X, U))) [Etale (cubeChartCoordinateMap k Γ(X, U) r)] :
    ∃ j : ((fieldNormalizationMap X L) ⁻¹ᵁ U).toScheme ≅
        Spec (CommRingCat.of (CubicRootAlgebra (branchLocalRatio (s ∘ π) v))),
      j.hom ≫ Spec.map (CommRingCat.ofHom
          (algebraMap Γ(X, U) (CubicRootAlgebra (branchLocalRatio (s ∘ π) v)))) =
        (fieldNormalizationMap X L ∣_ U) ≫ hU.isoSpec.hom := by
  let _ : IsFractionRing Γ(X, U) X.functionField := functionField_isFractionRing_of_isAffineOpen X U hU
  let _ : IsDomain (BranchAlgebra s) := branchAlgebra_isDomain s e
  let _ : IsIntegrallyClosed (BranchAlgebra s) := branchMixedModel_normal k s π v hv r B hr hUnit h3
  let χ := branchNormalizationChartIso X L U hU s e
  let f := branchMixedModelEquiv s π v hv
  let j := Scheme.Spec.mapIso f.toRingEquiv.toCommRingCatIso.symm.op
  refine ⟨χ ≪≫ j, ?_⟩
  have h : CommRingCat.ofHom (algebraMap Γ(X, U) _) ≫ CommRingCat.ofHom f.symm.toRingHom =
      CommRingCat.ofHom (algebraMap Γ(X, U) (BranchAlgebra s)) :=
    CommRingCat.hom_ext (RingHom.ext f.symm.commutes)
  change (χ.hom ≫ Spec.map (CommRingCat.ofHom f.symm.toRingHom)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) _)) = _
  rw [Category.assoc, ← Spec.map_comp, h]
  exact branchNormalizationChartIso_comp X L U hU s e

/-- The restriction to the transverse branch chart is smooth of relative
dimension three over the ground field. -/
theorem branchNormalization_mixedChart_smoothOfRelativeDimension (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U]
    [Algebra k Γ(X, U)] (s : Fin 4 → Γ(X, U))
    (e : BranchAlgebra (algebraMap Γ(X, U) X.functionField ∘ s) ≃ₐ[X.functionField] L)
    (π : Equiv.Perm (Fin 4)) (v : Γ(X, U)ˣ) (hv : s (π 3) = (v : Γ(X, U)))
    (r : Fin 3 → Γ(X, U)) (B : Finset (Fin 3))
    (hr : ∀ i ∈ B, r i = branchLocalRatio (s ∘ π) v i)
    (hUnit : ∀ i ∉ B, IsUnit (branchLocalRatio (s ∘ π) v i))
    (h3 : IsUnit (3 : Γ(X, U))) [Etale (cubeChartCoordinateMap k Γ(X, U) r)] :
    SmoothOfRelativeDimension 3 ((fieldNormalizationMap X L ∣_ U) ≫ hU.isoSpec.hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, U)))) := by
  obtain ⟨j, hj⟩ := branchNormalization_hasMixedChart k X L U hU s e π v hv r B hr hUnit h3
  let A := Γ(X, U)
  let a := branchLocalRatio (s ∘ π) v
  let P := CubicRootAlgebra a
  let g := Spec.map (CommRingCat.ofHom (algebraMap k P))
  let p := Spec.map (CommRingCat.ofHom (algebraMap A P))
  let b := Spec.map (CommRingCat.ofHom (algebraMap k A))
  have hBase : p ≫ b = g := by
    unfold p b g
    rw [← Spec.map_comp]
    rfl
  have h : j.hom ≫ g = (fieldNormalizationMap X L ∣_ U) ≫ hU.isoSpec.hom ≫ b := by
    rw [← hBase, ← Category.assoc, hj, Category.assoc]
  rw [← h]
  letI : SmoothOfRelativeDimension 3 g := mixedChart_smoothOfRelativeDimension k A a r B hr hUnit h3
  exact inferInstanceAs (SmoothOfRelativeDimension (0 + 3) (j.hom ≫ g))

/-- The restriction to the transverse branch chart is smooth over the ground field. -/
theorem branchNormalization_mixedChart_smooth (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U]
    [Algebra k Γ(X, U)] (s : Fin 4 → Γ(X, U))
    (e : BranchAlgebra (algebraMap Γ(X, U) X.functionField ∘ s) ≃ₐ[X.functionField] L)
    (π : Equiv.Perm (Fin 4)) (v : Γ(X, U)ˣ) (hv : s (π 3) = (v : Γ(X, U)))
    (r : Fin 3 → Γ(X, U)) (B : Finset (Fin 3))
    (hr : ∀ i ∈ B, r i = branchLocalRatio (s ∘ π) v i)
    (hUnit : ∀ i ∉ B, IsUnit (branchLocalRatio (s ∘ π) v i))
    (h3 : IsUnit (3 : Γ(X, U))) [Etale (cubeChartCoordinateMap k Γ(X, U) r)] :
    Smooth ((fieldNormalizationMap X L ∣_ U) ≫ hU.isoSpec.hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, U)))) := by
  letI := branchNormalization_mixedChart_smoothOfRelativeDimension k X L U hU s e π v hv r B hr hUnit h3
  exact SmoothOfRelativeDimension.smooth 3 _

end

end Uniruledness.AbelianCover
