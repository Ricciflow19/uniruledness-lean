import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Uniruledness.AbelianCover.BranchCubicQuotient

/-!
# The projective incidence equations of the branch cover
-/

namespace Uniruledness.AbelianCover

open MvPolynomial

noncomputable section

variable {R : Type*} [CommRing R]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The homogeneous pair relation between two branch coordinates. -/
def branchIncidenceEquation (s : Fin 4 → R) (ij : Fin 4 × Fin 4) :
    MvPolynomial (Fin 4) R :=
  C (s ij.1) * X ij.2 ^ 3 - C (s ij.2) * X ij.1 ^ 3

theorem branchIncidenceEquation_homogeneous (s : Fin 4 → R) (ij : Fin 4 × Fin 4) :
    (branchIncidenceEquation s ij).IsHomogeneous 3 := by
  change branchIncidenceEquation s ij ∈ homogeneousSubmodule (Fin 4) R 3
  exact (homogeneousSubmodule (Fin 4) R 3).sub_mem
    (isHomogeneous_C_mul_X_pow (s ij.1) ij.2 3)
    (isHomogeneous_C_mul_X_pow (s ij.2) ij.1 3)

theorem branchIncidenceEquation_map {S : Type*} [CommRing S] (f : R →+* S)
    (s : Fin 4 → R) (ij : Fin 4 × Fin 4) :
    MvPolynomial.map f (branchIncidenceEquation s ij) = branchIncidenceEquation (f ∘ s) ij := by
  simp [branchIncidenceEquation]

/-- The equations determine a homogeneous ideal in the projective coordinate ring. -/
def branchIncidenceIdeal (s : Fin 4 → R) :
    HomogeneousIdeal (homogeneousSubmodule (Fin 4) R) :=
  ⟨Ideal.span (Set.range (branchIncidenceEquation s)),
    Ideal.homogeneous_span _ _ (by
      rintro _ ⟨ij, rfl⟩
      exact ⟨3, branchIncidenceEquation_homogeneous s ij⟩)⟩

/-- Restricting coefficients carries the incidence ideal to the ideal
of the restricted branch sections. -/
theorem branchIncidenceIdeal_map {S : Type*} [CommRing S] (f : R →+* S) (s : Fin 4 → R) :
    Ideal.map (MvPolynomial.map f) (branchIncidenceIdeal s).toIdeal =
      (branchIncidenceIdeal (f ∘ s)).toIdeal := by
  change Ideal.map (MvPolynomial.map f) (Ideal.span (Set.range (branchIncidenceEquation s))) =
    Ideal.span (Set.range (branchIncidenceEquation (f ∘ s)))
  rw [Ideal.map_span]
  congr 1
  ext p
  constructor
  · rintro ⟨_, ⟨ij, rfl⟩, rfl⟩
    exact ⟨ij, (branchIncidenceEquation_map f s ij).symm⟩
  · rintro ⟨ij, rfl⟩
    exact ⟨branchIncidenceEquation s ij, Set.mem_range_self ij, branchIncidenceEquation_map f s ij⟩

/-- Changing the local frame of the branch line bundle multiplies all
four branch equations by the same unit, preserving the incidence ideal. -/
theorem branchIncidenceIdeal_unit_mul (s : Fin 4 → R) (u : Rˣ) :
    branchIncidenceIdeal (fun i => (u : R) * s i) = branchIncidenceIdeal s := by
  apply HomogeneousIdeal.ext
  change Ideal.span (Set.range (branchIncidenceEquation (fun i => (u : R) * s i))) =
    Ideal.span (Set.range (branchIncidenceEquation s))
  have h (ij : Fin 4 × Fin 4) :
      branchIncidenceEquation (fun i => (u : R) * s i) ij =
        C (u : R) * branchIncidenceEquation s ij := by
    simp only [branchIncidenceEquation, map_mul]
    ring
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨ij, rfl⟩
    rw [h]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self ij))
  · rintro _ ⟨ij, rfl⟩
    have hInv := Ideal.mul_mem_left
      (Ideal.span (Set.range (branchIncidenceEquation (fun i => (u : R) * s i))))
      (C (↑(u⁻¹) : R)) (Ideal.subset_span (Set.mem_range_self ij))
    rw [h, ← mul_assoc, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      map_one, one_mul] at hInv
    exact hInv

/-- After setting the fourth projective coordinate to one, these are
the four remaining coordinate expressions. -/
def branchIncidenceAffineCoordinate : Fin 4 → MvPolynomial (Fin 3) R :=
  Fin.lastCases 1 X

@[simp]
theorem branchIncidenceAffineCoordinate_last :
    branchIncidenceAffineCoordinate (R := R) (3 : Fin 4) = 1 :=
  Fin.lastCases_last

/-- Dehomogenize the projective pair relation on the fourth chart. -/
def branchIncidenceAffineEquation (s : Fin 4 → R) (ij : Fin 4 × Fin 4) :
    MvPolynomial (Fin 3) R :=
  branchIncidenceAffineCoordinate ij.2 ^ 3 * C (s ij.1) -
    branchIncidenceAffineCoordinate ij.1 ^ 3 * C (s ij.2)

theorem branchIncidenceEquation_dehomogenize (s : Fin 4 → R) (ij : Fin 4 × Fin 4) :
    (aeval (branchIncidenceAffineCoordinate (R := R))) (branchIncidenceEquation s ij) =
      branchIncidenceAffineEquation s ij := by
  simp [branchIncidenceEquation, branchIncidenceAffineEquation, mul_comm]

theorem branchIncidenceAffineEquation_last (s : Fin 4 → R) (i : Fin 3) :
    branchIncidenceAffineEquation s (3, i.castSucc) = branchCubicRelation s i := by
  simp only [branchIncidenceAffineEquation, branchIncidenceAffineCoordinate_last, one_pow, one_mul,
    branchCubicRelation]
  simp only [branchIncidenceAffineCoordinate, Fin.lastCases_castSucc]

/-- On the base open where the fourth section is a unit, the full
projective incidence ideal is exactly the ideal of three cube equations. -/
theorem branchIncidenceAffineIdeal_eq (s : Fin 4 → R) (u : Rˣ) (hu : s 3 = ↑u) :
    Ideal.span (Set.range (branchIncidenceAffineEquation s)) =
      Ideal.span (Set.range (branchCubicRelation s)) := by
  let I := Ideal.span (Set.range (branchCubicRelation s))
  let w : Fin 4 → MvPolynomial (Fin 3) R := branchIncidenceAffineCoordinate
  let c : R →+* MvPolynomial (Fin 3) R := C
  have hR (i : Fin 4) : w i ^ 3 * c (s 3) - c (s i) ∈ I := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change w 3 ^ 3 * c (s 3) - c (s 3) ∈ I
      simp [w]
    · change w j.castSucc ^ 3 * c (s 3) - c (s j.castSucc) ∈ I
      simp only [w, branchIncidenceAffineCoordinate, Fin.lastCases_castSucc]
      exact Ideal.subset_span (Set.mem_range_self j)
  have hUnit : c (↑(u⁻¹) : R) * c (s 3) = 1 := by
    rw [← map_mul, hu, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    let v := branchIncidenceAffineEquation s (i, j)
    have hMul : c (s 3) * v =
        c (s i) * (w j ^ 3 * c (s 3) - c (s j)) -
        c (s j) * (w i ^ 3 * c (s 3) - c (s i)) := by
      change c (s 3) * (w j ^ 3 * c (s i) - w i ^ 3 * c (s j)) = _
      ring
    have hMem : c (s 3) * v ∈ I := by
      rw [hMul]
      exact I.sub_mem (I.mul_mem_left _ (hR j)) (I.mul_mem_left _ (hR i))
    have hCancel := I.mul_mem_left (c (↑(u⁻¹) : R)) hMem
    rw [← mul_assoc, hUnit, one_mul] at hCancel
    exact hCancel
  · rintro _ ⟨i, rfl⟩
    rw [← branchIncidenceAffineEquation_last]
    exact Ideal.subset_span (Set.mem_range_self (3, i.castSucc))

/-- On a projective incidence point, the branch sections and projective
coordinates have the same nonvanishing indices. -/
theorem branchIncidence_notMem_iff (s w : Fin 4 → R) (P : Ideal R) (hP : P.IsPrime)
    (hEq : ∀ i j, w j ^ 3 * s i - w i ^ 3 * s j ∈ P)
    (hs : ∃ i, s i ∉ P) (hw : ∃ i, w i ∉ P) (i : Fin 4) :
    s i ∉ P ↔ w i ∉ P := by
  have hCube (j : Fin 4) : w j ^ 3 ∈ P ↔ w j ∈ P :=
    hP.pow_mem_iff_mem 3 (by decide)
  constructor
  · intro hi hwi
    obtain ⟨j, hj⟩ := hw
    have hm : w j ^ 3 * s i ∈ P := by
      have h := P.add_mem (hEq i j) (P.mul_mem_right (s j) ((hCube i).mpr hwi))
      simpa only [sub_add_cancel] using h
    exact hi ((hP.mem_or_mem hm).resolve_left (fun h => hj ((hCube j).mp h)))
  · intro hi hsi
    obtain ⟨j, hj⟩ := hs
    have hm : w i ^ 3 * s j ∈ P := by
      have h := P.add_mem (hEq j i) (P.mul_mem_left (w j ^ 3) hsi)
      simpa only [sub_add_cancel] using h
    exact hj ((hP.mem_or_mem hm).resolve_left (fun h => hi ((hCube i).mp h)))

end

end Uniruledness.AbelianCover
