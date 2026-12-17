import Uniruledness.AbelianCover.BranchProjectiveIncidence
import Uniruledness.AppendixA.HomogeneousQuotientGrading
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

/-!
# Restricting the graded branch incidence algebra
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

abbrev BranchIncidenceRing (s : Fin 4 → R) :=
  MvPolynomial (Fin 4) R ⧸ (branchIncidenceIdeal s).toIdeal

abbrev branchIncidenceGrading (s : Fin 4 → R) :=
  homogeneousQuotientGrade (MvPolynomial.homogeneousSubmodule (Fin 4) R) (branchIncidenceIdeal s)

/-- Applying a base ring map to the coefficients preserves the defining incidence equations. -/
def branchIncidenceCoefficientMap (f : R →+* S) (s : Fin 4 → R) :
    BranchIncidenceRing s →+* BranchIncidenceRing (f ∘ s) :=
  Ideal.quotientMap _ (MvPolynomial.map f) (by
    rw [← branchIncidenceIdeal_map f s]
    exact Ideal.le_comap_map)

theorem branchIncidenceCoefficientMap_mk (f : R →+* S) (s : Fin 4 → R)
    (p : MvPolynomial (Fin 4) R) :
    branchIncidenceCoefficientMap f s (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (MvPolynomial.map f p) := rfl

/-- Restriction in the base preserves the projective grading. -/
def branchIncidenceCoefficientGradedMap (f : R →+* S) (s : Fin 4 → R) :
    branchIncidenceGrading s →+*ᵍ branchIncidenceGrading (f ∘ s) where
  __ := branchIncidenceCoefficientMap f s
  map_mem := by
    intro n x hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact ⟨MvPolynomial.map f p, MvPolynomial.IsHomogeneous.map hp f, rfl⟩

theorem branchIncidenceCoefficientMap_comp (f : R →+* S) (g : S →+* T) (s : Fin 4 → R) :
    (branchIncidenceCoefficientMap g (f ∘ s)).comp (branchIncidenceCoefficientMap f s) =
      branchIncidenceCoefficientMap (g.comp f) s := by
  apply RingHom.ext
  intro y
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  simp only [RingHom.comp_apply, branchIncidenceCoefficientMap_mk, MvPolynomial.map_map]
  rfl

private theorem homogeneous_mem_span_coordinates {n : ℕ} (hn : 0 < n)
    {p : MvPolynomial (Fin 4) R} (hp : p.IsHomogeneous n) :
    p ∈ Ideal.span (Set.range (MvPolynomial.X : Fin 4 → MvPolynomial (Fin 4) R)) := by
  let I := Ideal.span (Set.range (MvPolynomial.X : Fin 4 → MvPolynomial (Fin 4) R))
  let q := Ideal.Quotient.mk I
  have hC : p.constantCoeff = 0 := by
    by_contra h
    have h₀ : p.coeff (0 : Fin 4 →₀ ℕ) ≠ 0 := h
    have hd := hp h₀
    exact (Nat.ne_of_gt hn) (by simpa using hd.symm)
  have hEval (p : MvPolynomial (Fin 4) R) : q p = q (MvPolynomial.C p.constantCoeff) := by
    induction p using MvPolynomial.induction_on with
    | C r => simp
    | add x y hx hy => simp [hx, hy, map_add]
    | mul_X x i _ =>
        have hi : q (MvPolynomial.X i) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
        simp [hi]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [hEval, hC, map_zero, map_zero]

/-- Coefficient restriction carries enough positive-degree generators
to define a morphism on the projective spectra. -/
theorem branchIncidenceCoefficientGradedMap_irrelevant (f : R →+* S) (s : Fin 4 → R) :
    HomogeneousIdeal.irrelevant (branchIncidenceGrading (f ∘ s)) ≤
      (HomogeneousIdeal.irrelevant (branchIncidenceGrading s)).map (branchIncidenceCoefficientGradedMap f s) := by
  rw [HomogeneousIdeal.irrelevant_le]
  intro n hn y hy
  obtain ⟨p, hp, rfl⟩ := hy
  let q := homogeneousQuotientGradedMap (MvPolynomial.homogeneousSubmodule (Fin 4) S)
    (branchIncidenceIdeal (f ∘ s))
  let q₀ := homogeneousQuotientGradedMap (MvPolynomial.homogeneousSubmodule (Fin 4) R)
    (branchIncidenceIdeal s)
  let J := ((HomogeneousIdeal.irrelevant (branchIncidenceGrading s)).map
    (branchIncidenceCoefficientGradedMap f s)).toIdeal
  change q p ∈ J
  have hX : Ideal.span (Set.range (fun i : Fin 4 => q (MvPolynomial.X i))) ≤ J := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hi : q₀ (MvPolynomial.X i) ∈ branchIncidenceGrading s 1 :=
      q₀.map_mem (MvPolynomial.isHomogeneous_X _ _)
    have hm := Ideal.mem_map_of_mem (branchIncidenceCoefficientGradedMap f s)
      (HomogeneousIdeal.mem_irrelevant_of_mem _ (by decide : 0 < (1 : ℕ)) hi)
    change (branchIncidenceCoefficientGradedMap f s) (q₀ (MvPolynomial.X i)) ∈ J at hm
    have he : (branchIncidenceCoefficientGradedMap f s) (q₀ (MvPolynomial.X i)) =
        q (MvPolynomial.X i) := by
      change Ideal.Quotient.mk _ (MvPolynomial.map f (MvPolynomial.X i)) = Ideal.Quotient.mk _ (MvPolynomial.X i)
      rw [MvPolynomial.map_X]
    rw [he] at hm
    exact hm
  apply hX
  change q p ∈ Ideal.span (Set.range (q ∘ MvPolynomial.X))
  have hRange : Set.range (q ∘ MvPolynomial.X) = q '' Set.range MvPolynomial.X := by
    ext a
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨MvPolynomial.X i, Set.mem_range_self i, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
  rw [hRange, ← Ideal.map_span]
  exact Ideal.mem_map_of_mem q (homogeneous_mem_span_coordinates hn hp)

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The base-restriction morphism on the projective incidence schemes. -/
def branchIncidenceCoefficientSchemeMap (f : R →+* S) (s : Fin 4 → R) :
    Proj (branchIncidenceGrading (f ∘ s)) ⟶ Proj (branchIncidenceGrading s) :=
  Proj.map (branchIncidenceCoefficientGradedMap f s) (branchIncidenceCoefficientGradedMap_irrelevant f s)

end

end Uniruledness.AbelianCover
