import Uniruledness.AbelianCover.ExplicitToricKummerSmooth
import Uniruledness.AbelianCover.TransverseBranchNormality

/-!
# Normality of the explicit character algebras on the maximal toric charts
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry KaehlerDifferential Uniruledness.AppendixA

universe u

variable (K : Type u) [Field K] [CharZero K]

local instance : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

private theorem branchAlgebra_domain_of_genericMap {A F L : Type*} [CommRing A] [Field F] [Field L]
    [Algebra F L] (f : A →+* F) (hf : Function.Injective f) (s : Fin 4 → A)
    (χ : BranchAlgebra (f ∘ s) ≃ₐ[F] L) : IsDomain (BranchAlgebra s) :=
  Function.Injective.isDomain (χ.toRingHom.comp (branchAlgebraMap f s))
    (χ.injective.comp (branchAlgebraMap_injective f s hf))

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem hBranchPolynomialChart_characterDomain (i : MaximalChart)
    {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3) :
    IsDomain (BranchAlgebra (hBranchPolynomialSection K i)) := by
  let A := MvPolynomial (Fin 3) K
  let F := (toricScheme K).functionField
  let s := hBranchPolynomialSection K i
  let j := hBranchPolynomialChart K i
  let f : A →+* F := (affineChartFunctionFieldMap j).hom
  have hF : f ∘ s = hBranchFunctionFieldValue K i :=
    funext (hBranchPolynomialSection_functionField K i)
  let χ : BranchAlgebra (f ∘ s) ≃ₐ[F] KummerField (hBranchRatio K) := by
    rw [hF]
    exact hBranchGenericFiberEquiv K i hζ
  have hf : Function.Injective f := affineChartFunctionFieldMap_injective j
  exact branchAlgebra_domain_of_genericMap f hf s χ

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem hBranchPolynomialChart_normalAway (i : MaximalChart)
    [IsDomain (BranchAlgebra (hBranchPolynomialSection K i))]
    (p : Spec (CommRingCat.of (MvPolynomial (Fin 3) K))) :
    ∃ z : MvPolynomial (Fin 3) K, z ∉ p.asIdeal ∧ IsIntegrallyClosed
      (Localization.Away (algebraMap (MvPolynomial (Fin 3) K)
        (BranchAlgebra (hBranchPolynomialSection K i)) z)) := by
  let A := MvPolynomial (Fin 3) K
  let s := hBranchPolynomialSection K i
  let F := affinePointField p
  let g : A →+* F := affinePointFieldMap p
  let gₖ := g.comp (algebraMap K A)
  letI : CharZero F := ⟨fun m n h =>
    Nat.cast_injective (R := K) (gₖ.injective (by simpa only [map_natCast] using h))⟩
  obtain ⟨z, hz, hNormal⟩ := transverseBranch_exists_normal_away (k := K) (A := A) (F := F) g
    (mvPolynomialBasis K (Fin 3)) (MvPolynomial.X : Fin 3 → A) (mvPolynomialBasis_apply K (Fin 3))
    s (hBranchPolynomialSections_span_eq_top K i) (hBranchPolynomialSections_differentials K g i)
  refine ⟨z, ?_, hNormal⟩
  have hzOpen := (affineFieldPoint_mem_basicOpen g z).mpr hz
  rw [affineFieldPoint_pointFieldMap p] at hzOpen
  exact hzOpen

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Over every maximal toric chart, the explicit free character algebra is normal. -/
theorem hBranchPolynomialChart_characterNormal (i : MaximalChart)
    {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3) :
    IsIntegrallyClosed (BranchAlgebra (hBranchPolynomialSection K i)) := by
  letI : IsDomain (BranchAlgebra (hBranchPolynomialSection K i)) :=
    hBranchPolynomialChart_characterDomain K i hζ
  exact branchAlgebra_isIntegrallyClosed_of_away (hBranchPolynomialSection K i)
    (hBranchPolynomialChart_normalAway K i)

end Uniruledness.AbelianCover
