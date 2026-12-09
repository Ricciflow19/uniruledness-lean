import Mathlib.Algebra.Squarefree.Basic
import Uniruledness.AbelianCover.ExplicitToricKummerSmooth
import Uniruledness.AbelianCover.ToricSectionZeroScheme

/-!
# The local branch equations cut out reduced zero schemes
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits KaehlerDifferential Uniruledness.AppendixA

universe u

variable (K : Type u) [Field K] [CharZero K]

local instance branchReducedBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem polynomial_squarefree_of_differential (s : MvPolynomial (Fin 3) K)
    (hDeriv : ∀ {F : Type u} [Field F] [CharZero F] (f : MvPolynomial (Fin 3) K →+* F),
      f s = 0 → branchDifferentialAt f (mvPolynomialBasis K (Fin 3)) s ≠ 0) : Squarefree s := by
  classical
  let A := MvPolynomial (Fin 3) K
  intro d hd
  by_contra hnonunit
  let I : Ideal A := Ideal.span {d}
  have hI : I ≠ ⊤ := fun h => hnonunit (Ideal.span_singleton_eq_top.mp h)
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hI
  let F := A ⧸ M
  letI : M.IsMaximal := hM
  letI : Field F := Ideal.Quotient.field M
  let f : A →+* F := Ideal.Quotient.mk M
  let k' : K →+* F := f.comp MvPolynomial.C
  letI : CharZero F := ⟨fun m n h =>
    Nat.cast_injective (R := K) (k'.injective (by simpa only [map_natCast] using h))⟩
  obtain ⟨q, hs⟩ := hd
  change s = d * d * q at hs
  have hf : f d = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hIM (Ideal.subset_span (by simp)))
  have hz : f s = 0 := by rw [hs, map_mul, map_mul, hf, zero_mul, zero_mul]
  have hDer : branchDifferentialAt f (mvPolynomialBasis K (Fin 3)) s = 0 := by
    funext j
    change f ((mvPolynomialBasis K (Fin 3)).repr (D K A s) j) = 0
    rw [mvPolynomialBasis_repr_apply, hs]
    simp only [MvPolynomial.pderiv_mul, map_add, map_mul, hf, zero_mul, mul_zero, add_zero]
  exact hDeriv f hz hDer

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A square divisor of a local branch equation would make all its
partials vanish in a residue field, contrary to transversality. -/
theorem hBranchPolynomialSection_squarefree (i : MaximalChart) (b : Fin 4) :
    Squarefree (hBranchPolynomialSection K i b) := by
  apply polynomial_squarefree_of_differential K
  intro F _ _ f hz
  let r : {j : Fin 4 // f (hBranchPolynomialSection K i j) = 0} := ⟨b, hz⟩
  exact (hBranchPolynomialSections_differentials K f i).ne_zero r

set_option backward.isDefEq.respectTransparency false in
/-- The geometric branch equation generates a radical ideal in the
original toric chart ring. -/
theorem hBranchChartIdeal_isRadical (i : MaximalChart) (b : Fin 4) :
    (Ideal.span {(hBranchSection K b).onChart i}).IsRadical := by
  let e := maximalChartRingEquiv K i
  let s := (hBranchSection K b).onChart i
  have hSquare : Squarefree (e s) := hBranchPolynomialSection_squarefree K i b
  intro x hx
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hx
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hn
  have hPower : e x ^ n = e s * e q := by
    simpa only [map_mul, map_pow] using congrArg e hq
  obtain ⟨z, hz⟩ := hSquare.isRadical n (e x) ⟨e q, hPower⟩
  refine Ideal.mem_span_singleton.mpr ⟨e.symm z, e.injective ?_⟩
  rw [map_mul, e.apply_symm_apply]
  exact hz

set_option backward.isDefEq.respectTransparency false in
/-- The actual reduced branch divisor has the principal quotient chart
given by its original equation. -/
theorem hBranchZero_has_principalChart (b : Fin 4) (i : MaximalChart) :
    let f := maximalChartInclusion K i
    let g := hBranchZeroInclusion K b
    let I := Ideal.span {(hBranchSection K b).onChart i}
    ∃ e : pullback f g ≅ Spec (CommRingCat.of (ChartRing K (chartFacets i) ⧸ I)),
      pullback.fst f g = e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) := by
  let σ := hBranchSection K b
  let f := maximalChartInclusion K i
  let g := hBranchZeroInclusion K b
  let I := Ideal.span {σ.onChart i}
  letI : IsOpenImmersion f := maximalChartInclusion_isOpenImmersion K i
  letI : AlgebraicGeometry.IsReduced (hBranchZeroScheme K b) :=
    vanishingSubscheme_isReduced ⟨toricSectionZeroSet K σ, toricSectionZeroSet_isClosed K σ⟩
  have hClosed : IsClosedImmersion g :=
    inferInstanceAs (IsClosedImmersion (toricSectionZeroIdeal K σ).subschemeι)
  have hRange : Set.range (⇑g) = toricSectionZeroSet K σ :=
    Scheme.IdealSheafData.range_subschemeι (toricSectionZeroIdeal K σ)
  apply reducedClosedPullback_specQuotient f g hClosed I (hBranchChartIdeal_isRadical K i b)
  rw [hRange, PrimeSpectrum.zeroLocus_span]
  ext x
  exact maximalChartInclusion_mem_toricSectionZeroSet_iff K σ i x

end Uniruledness.AbelianCover
