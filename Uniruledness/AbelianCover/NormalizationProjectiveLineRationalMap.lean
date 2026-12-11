import Mathlib.AlgebraicGeometry.Birational.Dominant
import Uniruledness.AbelianCover.NormalizationRationalLineFamily
import Uniruledness.AppendixA.ProjectiveCoordinateChart

/-!
# Dominant rational maps from the projective line over the family parameters
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false in
/-- A dominant morphism defined on a dense open immersion determines
a dominant rational map over the ground scheme. -/
theorem exists_dominantRationalMap_of_denseOpenImmersion
    {U P Z S : Scheme.{u}} (i : U ⟶ P) (q : U ⟶ Z) (p : P ⟶ S) (z : Z ⟶ S)
    (h : q ≫ z = i ≫ p) [IsOpenImmersion i] [IsDominant i] [IsDominant q] :
    ∃ f : P ⤏ Z, f.IsDominant ∧ f.IsOver p z := by
  let e := i.isoOpensRange
  let f : P.PartialMap Z := ⟨i.opensRange, i.denseRange, e.inv ≫ q⟩
  letI : IsDominant f.hom := inferInstanceAs (IsDominant (e.inv ≫ q))
  letI : f.IsOver p z := by
    constructor
    change (e.inv ≫ q) ≫ z = i.opensRange.ι ≫ p
    rw [Category.assoc, h, ← Category.assoc, Scheme.Hom.isoOpensRange_inv_comp]
  exact ⟨f.toRationalMap, inferInstance, inferInstance⟩

private abbrev LineCoordinates : Type u := ULift.{u} (Fin 2)

private def lineLast : LineCoordinates.{u} := ⟨1⟩

private abbrev AffineLineVariables : Type u := {k : LineCoordinates.{u} // k ≠ lineLast}

private instance projectiveLineStandardVariable : Unique AffineLineVariables.{u} where
  default := ⟨⟨0⟩, by decide⟩
  uniq := by
    intro x
    have hx : (x.val.down : ℕ) ≠ 1 := by
      intro h
      exact x.property (ULift.ext (Fin.ext h))
    apply Subtype.ext
    apply ULift.ext
    apply Fin.ext
    change (x.val.down : ℕ) = 0
    omega

private abbrev PLine (A : Type u) [CommRing A] := polynomialProjectiveSpace LineCoordinates.{u} A

private def lineAffineInclusion (A : Type u) [CommRing A] :
    Spec (CommRingCat.of (Polynomial A)) ⟶ PLine A :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.uniqueAlgEquiv A AffineLineVariables.{u}).toRingHom) ≫
    projectiveCoordinateInclusion A lineLast.{u}

set_option backward.isDefEq.respectTransparency false in
private theorem lineAffineInclusion_comp (A : Type u) [CommRing A] :
    lineAffineInclusion A ≫ polynomialProjectiveStructureMap LineCoordinates.{u} A =
      Spec.map (CommRingCat.ofHom (algebraMap A (Polynomial A))) := by
  rw [lineAffineInclusion, Category.assoc, projectiveCoordinateInclusion_comp_structureMap,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact (MvPolynomial.uniqueAlgEquiv A AffineLineVariables.{u}).commutes x

set_option backward.isDefEq.respectTransparency false in
private theorem lineAffineInclusion_open_dominant (A : Type u) [CommRing A] [IsDomain A] :
    IsOpenImmersion (lineAffineInclusion A) ∧ IsDominant (lineAffineInclusion A) := by
  let e := Scheme.Spec.mapIso
    (MvPolynomial.uniqueAlgEquiv A AffineLineVariables.{u}).toRingEquiv.toCommRingCatIso.op
  let j := projectiveCoordinateInclusion A lineLast.{u}
  letI : IsDominant j := projectiveCoordinateInclusion_isDominant A lineLast.{u}
  letI : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (projectiveCoordinateInclusion A lineLast.{u}))
  change IsOpenImmersion (e.hom ≫ j) ∧ IsDominant (e.hom ≫ j)
  exact ⟨IsOpenImmersion.comp _ _, inferInstance⟩

variable (K : Type u) [Field K] [CharZero K]

local instance projectiveLineRationalBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

private abbrev E := RatFunc (KummerField (branchScrollGenericCubicRatios K))

set_option maxRecDepth 3072 in
set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The normalized threefold is dominated by a rational map from the
projective line over an integral finite type algebra of parameters. -/
theorem hBranchNormalization_has_dominantProjectiveLineRationalMap {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3) :
    let z := toricKummerCoverMap K (hBranchRatio K) ≫ toricStructureMap K
    ∃ (A : Subalgebra K (E K)) (_ : Algebra.FiniteType K A),
      ∃ f : PLine A ⤏ toricKummerCover K (hBranchRatio K),
        f.IsDominant ∧ f.IsOver
          (polynomialProjectiveStructureMap LineCoordinates.{u} A ≫
            Spec.map (CommRingCat.ofHom (algebraMap K A))) z := by
  obtain ⟨A, hA, d, hd, q, hQ, hq⟩ := hBranchNormalization_dominantRationalLineFamily K hξ hζ
  let z := toricKummerCoverMap K (hBranchRatio K) ≫ toricStructureMap K
  let s := Spec.map (CommRingCat.ofHom (algebraMap K A))
  let p := polynomialProjectiveStructureMap LineCoordinates.{u} A
  let l := Spec.map (CommRingCat.ofHom (algebraMap (Polynomial A) (Localization.Away d)))
  let b := lineAffineInclusion A
  letI : IsOpenImmersion l := IsOpenImmersion.of_isLocalization d
  letI : IsDominant l := by
    constructor
    change DenseRange (PrimeSpectrum.comap (algebraMap (Polynomial A) (Localization.Away d)))
    have h := IsLocalization.injective (Localization.Away d) (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical, (RingHom.injective_iff_ker_eq_bot _).mp h]
    exact bot_le
  obtain ⟨hb, hB⟩ := lineAffineInclusion_open_dominant A
  letI : IsOpenImmersion b := hb
  letI : IsDominant b := hB
  letI : IsDominant q := hQ
  have hbGround : b ≫ p = Spec.map (CommRingCat.ofHom (algebraMap A (Polynomial A))) :=
    lineAffineInclusion_comp A
  have hqGround : q ≫ z = Spec.map (CommRingCat.ofHom (algebraMap K (Localization.Away d))) := hq
  have h : q ≫ z = (l ≫ b) ≫ p ≫ s := by
    rw [Category.assoc l, ← Category.assoc b, hbGround, hqGround]
    change _ = Spec.map (CommRingCat.ofHom (algebraMap (Polynomial A) (Localization.Away d))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A (Polynomial A))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K A))
    rw [← Spec.map_comp, ← Spec.map_comp]
    rfl
  exact ⟨A, hA, exists_dominantRationalMap_of_denseOpenImmersion (l ≫ b) q (p ≫ s) z h⟩

end

end Uniruledness.AbelianCover
