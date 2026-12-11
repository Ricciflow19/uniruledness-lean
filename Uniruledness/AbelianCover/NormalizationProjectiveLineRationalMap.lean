import Mathlib.AlgebraicGeometry.Birational.Dominant
import Uniruledness.AbelianCover.NormalizationRationalLineFamily
import Uniruledness.AbelianCover.NormalizationRationalLineParameterDimension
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
private theorem lineFamily_toProjectiveRationalMap
    (A : Subalgebra K (E K)) {d : Polynomial A} (hd : d ≠ 0)
    (q : Spec (CommRingCat.of (Localization.Away d)) ⟶ toricKummerCover K (hBranchRatio K))
    (hQ : IsDominant q)
    (hq : q ≫ toricKummerCoverMap K (hBranchRatio K) ≫ toricStructureMap K =
      Spec.map (CommRingCat.ofHom (algebraMap K (Localization.Away d)))) :
    ∃ f : PLine A ⤏ toricKummerCover K (hBranchRatio K),
      f.IsDominant ∧ f.IsOver
        (polynomialProjectiveStructureMap LineCoordinates.{u} A ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))
        (toricKummerCoverMap K (hBranchRatio K) ≫ toricStructureMap K) := by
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
  exact exists_dominantRationalMap_of_denseOpenImmersion (l ≫ b) q (p ≫ s) z h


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
  exact ⟨A, hA, lineFamily_toProjectiveRationalMap K A hd q hQ hq⟩

attribute [local instance] branchAlgebraGround branchAlgebraGround_tower

set_option backward.isDefEq.respectTransparency false in
private theorem ringHom_injective_of_dominant_into_open {B D : Type u} [CommRing B] [IsDomain B] [CommRing D]
    {Z : Scheme.{u}} (j : Spec (CommRingCat.of B) ⟶ Z) [IsOpenImmersion j]
    (g : B →+* D) [IsDominant (Spec.map (CommRingCat.ofHom g) ≫ j)] : Function.Injective g := by
  let f := Spec.map (CommRingCat.ofHom g)
  letI : IsDominant f := IsDominant.of_comp_of_isOpenImmersion f j
  have h : DenseRange (PrimeSpectrum.comap g) := f.denseRange
  letI : (⊥ : Ideal B).IsPrime := Ideal.isPrime_bot
  have hKer := (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mp h
  exact (RingHom.injective_iff_ker_eq_bot g).mpr (le_antisymm (hKer.trans (nilradical_le_prime ⊥)) bot_le)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15500000 in
set_option backward.isDefEq.respectTransparency false in
/-- In the dominant projective-line rational map to the normalized
threefold, the finite type parameter algebra can be taken to have
transcendence degree two. -/
theorem hBranchNormalization_has_dominantProjectiveLineRationalMap_overSurface
    {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3) :
    let z := toricKummerCoverMap K (hBranchRatio K) ≫ toricStructureMap K
    ∃ (A : Subalgebra K (E K)) (_ : Algebra.FiniteType K A),
      Algebra.trdeg K A = 2 ∧ ∃ f : PLine A ⤏ toricKummerCover K (hBranchRatio K),
        f.IsDominant ∧ f.IsOver
          (polynomialProjectiveStructureMap LineCoordinates.{u} A ≫
            Spec.map (CommRingCat.ofHom (algebraMap K A))) z := by
  let n := toricKummerCoverMap K (hBranchRatio K)
  let m := maximalChartInclusion K 0
  letI : IsOpenImmersion m := maximalChartInclusion_isOpenImmersion K 0
  let V := n ⁻¹ᵁ (m ''ᵁ ⊤)
  let B := BranchAlgebra (hBranchChartSections K 0)
  obtain ⟨A, hA, d, hd, q, hQ, hq, e, g, j, hQg, _, _⟩ :=
    hBranchNormalization_dominantNonconstantRationalLineFamily K hξ hζ
  obtain ⟨r, hr⟩ := hBranchNormalization_chart_injects_into_rationalLine K hξ
  letI : IsDomain B := Function.Injective.isDomain r.toRingHom hr
  let k : Spec (CommRingCat.of B) ⟶ toricKummerCover K (hBranchRatio K) := e.inv ≫ V.ι
  letI : IsOpenImmersion k := inferInstanceAs (IsOpenImmersion (e.inv ≫ V.ι))
  have hk : q = Spec.map (CommRingCat.ofHom g.toRingHom) ≫ k := hQg
  letI : IsDominant (Spec.map (CommRingCat.ofHom g.toRingHom) ≫ k) := hk ▸ hQ
  have hg : Function.Injective g := ringHom_injective_of_dominant_into_open k g.toRingHom
  exact ⟨A, hA, hBranchNormalization_rationalLineParameter_trdeg_eq_two K A hd g hg,
    lineFamily_toProjectiveRationalMap K A hd q hQ hq⟩

end

end Uniruledness.AbelianCover
