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

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
/-- A square divisor of a local branch equation would make all its
partials vanish in a residue field. The verified transverse derivative
calculation rules this out on every chart. -/
theorem hBranchPolynomialSection_squarefree (i : MaximalChart) (b : Fin 4) :
    Squarefree (hBranchPolynomialSection K i b) := by
  classical
  let A := MvPolynomial (Fin 3) K
  let s := hBranchPolynomialSection K i b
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
  have hf : f d = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hIM (Ideal.subset_span (by simp)))
  have hz : f s = 0 := by rw [hs, map_mul, map_mul, hf, zero_mul, zero_mul]
  have hDer : branchDifferentialAt f (mvPolynomialBasis K (Fin 3)) s = 0 := by
    funext j
    change f ((mvPolynomialBasis K (Fin 3)).repr (D K A s) j) = 0
    rw [mvPolynomialBasis_repr_apply, hs]
    simp only [MvPolynomial.pderiv_mul, map_add, map_mul, hf, zero_mul, mul_zero, zero_add, add_zero]
  exact ((hBranchPolynomialSections_differentials K f i).ne_zero ⟨b, hz⟩) hDer

set_option backward.isDefEq.respectTransparency false in
/-- The geometric branch equation generates a radical ideal in the
original toric chart ring. -/
theorem hBranchChartIdeal_isRadical (i : MaximalChart) (b : Fin 4) :
    (Ideal.span {(hBranchSection K b).onChart i}).IsRadical := by
  let e := maximalChartRingEquiv K i
  let s := (hBranchSection K b).onChart i
  have hSquare : Squarefree s := by
    intro d hd
    have hdiv : e d * e d ∣ e s := by
      simpa only [map_mul] using map_dvd e.toRingHom hd
    have hunit := (hBranchPolynomialSection_squarefree K i b) (e d) hdiv
    have hback := hunit.map e.symm.toRingEquiv.toMonoidHom
    change IsUnit (e.symm (e d)) at hback
    simpa only [AlgEquiv.symm_apply_apply] using hback
  intro x hx
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hx
  exact Ideal.mem_span_singleton.mpr (hSquare.isRadical n x (Ideal.mem_span_singleton.mp hn))

/-- The actual reduced branch divisor has the principal quotient chart
given by its original equation. -/
theorem hBranchZero_has_principalChart (b : Fin 4) (i : MaximalChart) :
    let f := maximalChartInclusion K i
    let g := hBranchZeroInclusion K b
    let I := Ideal.span {(hBranchSection K b).onChart i}
    ∃ e : pullback f g ≅ Spec (CommRingCat.of (ChartRing K (chartFacets i) ⧸ I)),
      pullback.fst f g = e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) := by
  simpa only [(hBranchChartIdeal_isRadical K i b).radical] using hBranchZero_has_chart K b i

end Uniruledness.AbelianCover
