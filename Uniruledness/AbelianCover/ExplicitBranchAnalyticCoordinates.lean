import Uniruledness.AbelianCover.ExplicitComplexKummerCover
import Uniruledness.AbelianCover.ExplicitToricKummerSmooth
import Uniruledness.AppendixA.ComplexPolynomialCoordinates

/-!
# Actual analytic coordinates adapted to the explicit branch equations
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry KaehlerDifferential Uniruledness.AppendixA

noncomputable section

local instance analyticBranchIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ

local instance analyticBranchCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

private abbrev A := MvPolynomial (Fin 3) ℂ
private abbrev V := Fin 3 → ℂ

set_option maxRecDepth 3072 in
set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
/-- At each complex point of an original polynomial chart, the
explicit branch polynomials vanishing there can be used as part of a
local complex coordinate system. One of the other branch values is
nonzero and can be chosen as the denominator for the cubic equations. -/
theorem hBranchPolynomialSections_has_analyticCoordinates (i : MaximalChart) (z : V) :
    ∃ (π : Equiv.Perm (Fin 4)) (B : Finset (Fin 3)) (r : Fin 3 → A)
      (e : OpenPartialHomeomorph V V),
      MvPolynomial.aeval z (hBranchPolynomialSection ℂ i (π 3)) ≠ 0 ∧
      (∀ j, j ∈ B ↔ MvPolynomial.aeval z (hBranchPolynomialSection ℂ i (π j.castSucc)) = 0) ∧
      (∀ j ∈ B, r j = hBranchPolynomialSection ℂ i (π j.castSucc)) ∧
      z ∈ e.source ∧ (e : V → V) = fun x j => MvPolynomial.aeval x (r j) := by
  classical
  let f : A →+* ℂ := (MvPolynomial.aeval z).toRingHom
  let s := hBranchPolynomialSection ℂ i
  let b := mvPolynomialBasis ℂ (Fin 3)
  have hNZ : ∃ j, f (s j) ≠ 0 := by
    by_contra! h
    have hKer : Ideal.span (Set.range s) ≤ RingHom.ker f := by
      apply Ideal.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact RingHom.mem_ker.mpr (h j)
    have h1 : (1 : A) ∈ RingHom.ker f := hKer (by rw [hBranchPolynomialSections_span_eq_top ℂ i]; trivial)
    have hz := RingHom.mem_ker.mp h1
    exact one_ne_zero (by simpa only [map_one] using hz)
  obtain ⟨j, hj⟩ := hNZ
  let π : Equiv.Perm (Fin 4) := Equiv.swap 3 j
  have hπ : f (s (π 3)) ≠ 0 := by simpa [π] using hj
  let t (k : Fin 3) := s (π k.castSucc)
  let B : Finset (Fin 3) := Finset.univ.filter (fun k => f (t k) = 0)
  have hB (k : Fin 3) : k ∈ B ↔ f (t k) = 0 := by simp [B]
  let u (k : (B : Set (Fin 3))) : {j : Fin 4 // f (s j) = 0} :=
    ⟨π k.val.castSucc, (hB k.val).mp k.property⟩
  have hu : Function.Injective u := by
    intro x y h
    exact Subtype.ext (Fin.castSucc_injective 3 (π.injective (congrArg Subtype.val h)))
  have hInd := (hBranchPolynomialSections_differentials ℂ f i).comp u hu
  obtain ⟨r, hr, hDet⟩ := exists_transverseCoordinateList ℂ A f b MvPolynomial.X t
    (mvPolynomialBasis_apply ℂ (Fin 3)) B hInd
  have hM : f.mapMatrix (chartJacobian ℂ A b r) = (complexPolynomialJacobian r z).transpose := by
    ext k l
    change f (b.repr (D ℂ A (r l)) k) = MvPolynomial.aeval z (MvPolynomial.pderiv k (r l))
    rw [mvPolynomialBasis_repr_apply] <;> rfl
  rw [RingHom.map_det, hM, Matrix.det_transpose] at hDet
  obtain ⟨e, he, hF⟩ := complexPolynomialMap_has_localCoordinates r z hDet
  exact ⟨π, B, r, e, hπ, hB, hr, he, hF⟩

end

end Uniruledness.AbelianCover
