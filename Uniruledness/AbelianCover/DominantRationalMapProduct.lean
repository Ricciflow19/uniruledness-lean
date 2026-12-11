import Mathlib.AlgebraicGeometry.Birational.Dominant
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Uniruledness.AbelianCover.NormalizationProjectiveLineRationalMap

/-!
# Taking a flat product of a dominant rational map
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Uniruledness.AppendixA

noncomputable section

universe u

set_option maxRecDepth 3072 in
set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A dominant rational map over the ground scheme gives a dominant
rational map after taking a flat product. The product map is defined
over the second factor. -/
theorem exists_dominantRationalMap_product {P Z T S : Scheme.{u}}
    (p : P ⟶ S) (z : Z ⟶ S) (t : T ⟶ S)
    [NoetherianSpace P] [QuasiSeparatedSpace P] [QuasiSeparatedSpace Z] [IsReduced P] [IsReduced Z] [Flat t]
    (f : P ⤏ Z) [f.IsDominant] [f.IsOver p z] :
    ∃ g : pullback p t ⤏ pullback z t, g.IsDominant ∧ g.IsOver (pullback.snd p t) (pullback.snd z t) := by
  obtain ⟨a, ha, hA⟩ := f.exists_partialMap_over p z
  let i := a.domain.ι
  let q := a.hom
  have hDom : IsDominant q := by
    apply a.isDominant_toRationalMap_iff.mp
    rw [hA]
    infer_instance
  letI : IsDominant q := hDom
  letI : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion a.domain.ι)
  letI : IsDominant i := Scheme.Opens.isDominant_ι a.dense_domain
  letI : CompactSpace a.domain.toScheme := isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact _)
  letI : QuasiCompact q := quasiCompact_of_compactSpace q
  letI : QuasiCompact i := quasiCompact_of_compactSpace i
  letI : IsSchemeTheoreticallyDominant q := IsSchemeTheoreticallyDominant.of_isDominant q
  letI : IsSchemeTheoreticallyDominant i := IsSchemeTheoreticallyDominant.of_isDominant i
  let h : q ≫ z = i ≫ p := ha.over
  let e := pullbackRightPullbackFstIso z t q
  let b := pullbackRightPullbackFstIso p t i
  let c := pullback.congrHom h (rfl : t = t)
  let j := e.inv ≫ pullback.snd q (pullback.fst z t)
  let k := c.hom ≫ b.inv ≫ pullback.snd i (pullback.fst p t)
  letI : IsDominant j := inferInstanceAs (IsDominant (e.inv ≫ pullback.snd q (pullback.fst z t)))
  letI : IsDominant k := inferInstanceAs (IsDominant (c.hom ≫ b.inv ≫ pullback.snd i (pullback.fst p t)))
  letI : IsOpenImmersion k := inferInstanceAs (IsOpenImmersion (c.hom ≫ b.inv ≫ pullback.snd i (pullback.fst p t)))
  have hC {u v : a.domain.toScheme ⟶ S} (hu : u = v) :
      (pullback.congrHom hu (rfl : t = t)).hom ≫ pullback.snd v t = pullback.snd u t := by
    subst v
    simp [pullback.congrHom]
  have hEq : j ≫ pullback.snd z t = k ≫ pullback.snd p t := by
    simp only [j, e, k, b, c, Category.assoc, pullbackRightPullbackFstIso_inv_snd_snd, hC h]
  exact exists_dominantRationalMap_of_denseOpenImmersion k j (pullback.snd p t) (pullback.snd z t) hEq

variable (K : Type u) [Field K] [CharZero K]

local instance projectiveProductBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

private abbrev E := RatFunc (KummerField (branchScrollGenericCubicRatios K))
private abbrev J := ULift.{u} (Fin 2)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Over a flat spectator scheme, the actual product still has a
dominant projective-line family over that scheme and the same
two-dimensional parameter algebra. -/
theorem hBranchNormalization_product_dominantProjectiveLineRationalMap
    {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) [Flat t] :
    let z := toricKummerCoverMap K (hBranchRatio K) ≫ toricStructureMap K
    ∃ (A : Subalgebra K (E K)) (_ : Algebra.FiniteType K A), Algebra.trdeg K A = 2 ∧
      let a := polynomialProjectiveStructureMap J A ≫ Spec.map (CommRingCat.ofHom (algebraMap K A))
      ∃ r : pullback a t ⤏ pullback z t,
        r.IsDominant ∧ r.IsOver (pullback.snd a t) (pullback.snd z t) := by
  let z := toricKummerCoverMap K (hBranchRatio K) ≫ toricStructureMap K
  obtain ⟨A, hFinite, hDim, f, hf, hfOver⟩ :=
    hBranchNormalization_has_dominantProjectiveLineRationalMap_overSurface K hξ hζ
  let a₀ := polynomialProjectiveStructureMap J A
  let a := a₀ ≫ Spec.map (CommRingCat.ofHom (algebraMap K A))
  let P := polynomialProjectiveSpace J A
  letI : Algebra.FiniteType K A := hFinite
  letI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  letI : IsProper a₀ := polynomialProjectiveStructureMap_isProper J A
  letI : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace a₀
  letI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian a₀
  letI : IsNoetherian P := AlgebraicGeometry.IsNoetherian.mk
  letI : IsReduced P := by
    let C := polynomialProjectiveOpenCover J A
    apply (IsReduced.iff_of_openCover P C).mpr
    intro i
    change J at i
    exact inferInstanceAs (IsReduced (Spec (CommRingCat.of (MvPolynomial {j : J // j ≠ i} A))))
  letI : IsProper z := toricKummerCover_proper K (hBranchRatio K)
  letI : QuasiSeparatedSpace (toricKummerCover K (hBranchRatio K)) :=
    quasiSeparatedSpace_of_quasiSeparated z
  letI := hf
  letI := hfOver
  exact ⟨A, hFinite, hDim, exists_dominantRationalMap_product a z t f⟩

end

end Uniruledness.AbelianCover
