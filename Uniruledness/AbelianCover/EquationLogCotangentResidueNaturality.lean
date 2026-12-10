import Mathlib.Tactic.Abel
import Uniruledness.AbelianCover.EquationLogCotangentResidues
import Uniruledness.AbelianCover.LogCotangentLocalization

/-!
# Naturality of logarithmic residues under restrictions and units
-/

namespace Uniruledness.AbelianCover

open KaehlerDifferential

universe u

noncomputable section

variable (K A B L : Type u) [CommRing K] [CommRing A] [CommRing B] [IsDomain A] [IsDomain B] [Field L]
variable [Algebra K A] [Algebra K B] [Algebra K L] [Algebra A B] [Algebra A L] [Algebra B L]
variable [IsScalarTower K A B] [IsScalarTower K A L] [IsScalarTower K B L] [hABL : IsScalarTower A B L]
variable [hFracA : IsFractionRing A L] [IsFractionRing B L]
variable {ι : Type*} (s : ι → A) (v : ι → Bˣ)

private abbrev mappedEquation (i : ι) : B := algebraMap A B (s i)

private abbrev scaledEquation (i : ι) : B := (v i : B) * mappedEquation A B s i

private theorem scaledEquation_dvd (i : ι) :
    scaledEquation A B s v i ∣ mappedEquation A B s i := by
  refine ⟨(↑(v i)⁻¹ : B), ?_⟩
  change mappedEquation A B s i = ((v i : B) * mappedEquation A B s i) * (↑(v i)⁻¹ : B)
  rw [mul_comm (v i : B), mul_assoc, Units.mul_inv, mul_one]

/-- The map of residue coefficient rings when the restricted equation
is multiplied by a unit. -/
def equationResidueRestriction (i : ι) :
    A ⧸ Ideal.span {s i} →ₐ[A] B ⧸ Ideal.span {scaledEquation A B s v i} :=
  Ideal.quotientMapₐ (Ideal.span {scaledEquation A B s v i}) (Algebra.ofId A B)
    (Ideal.span_le.mpr (fun q hq => by
    have he : q = s i := Set.mem_singleton_iff.mp hq
    subst q
    change algebraMap A B (s i) ∈ Ideal.span {scaledEquation A B s v i}
    exact Ideal.mem_span_singleton.mpr (scaledEquation_dvd A B s v i)))

@[simp]
theorem equationResidueRestriction_mk (i : ι) (x : A) :
    equationResidueRestriction A B s v i (Ideal.Quotient.mk (Ideal.span {s i}) x) =
      Ideal.Quotient.mk (Ideal.span {scaledEquation A B s v i}) (algebraMap A B x) :=
  Ideal.quotient_map_mkₐ _ _ _

include hABL hFracA in
private theorem mappedEquation_ne_zero (hs : ∀ i, s i ≠ 0) (i : ι) :
    mappedEquation A B s i ≠ 0 := by
  intro h
  apply hs i
  apply IsFractionRing.injective A L
  change algebraMap A B (s i) = 0 at h
  rw [IsScalarTower.algebraMap_apply A B L]
  simp only [h, map_zero]

set_option backward.isDefEq.respectTransparency false in
/-- The regular and logarithmic forms restrict inside the common
fractional cotangent module. -/
def equationLogCotangentRestriction (hs : ∀ i, s i ≠ 0) :
    equationLogCotangent K A L s →ₗ[A]
      (equationLogCotangent K B L (scaledEquation A B s v)).restrictScalars A := by
  have he := equationLogCotangent_scale K B L (mappedEquation A B s)
    (mappedEquation_ne_zero A B L s hs) v
  have hInc : equationLogCotangent K A L s ≤
      (equationLogCotangent K B L (scaledEquation A B s v)).restrictScalars A := by
    rw [he]
    exact equationLogCotangent_le_restrictScalars K A B L s
  exact Submodule.inclusion hInc

@[simp]
theorem equationLogCotangentRestriction_val (hs : ∀ i, s i ≠ 0) (x : equationLogCotangent K A L s) :
    (equationLogCotangentRestriction K A B L s v hs x).val = x.val := rfl

variable [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 4800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Relative logarithmic residues commute with restriction of
coefficients, including a unit change of the branch equations. -/
theorem equationLogCotangentResidue_restrict (hs : ∀ i, s i ≠ 0)
    (hA : EquationLogCoefficientCriterion K A L s)
    (hB : EquationLogCoefficientCriterion K B L (scaledEquation A B s v))
    (x : equationLogCotangent K A L s) (i : ι) :
    equationLogCotangentResidue K B L _ hB (equationLogCotangentRestriction K A B L s v hs x) i =
      equationResidueRestriction A B s v i (equationLogCotangentResidue K A L s hA x i) := by
  let t := scaledEquation A B s v
  let R := equationLogCotangentRestriction K A B L s v hs
  let rA := equationLogCotangentResidue K A L s hA
  let rB := equationLogCotangentResidue K B L t hB
  let D := LinearMap.pi fun i => (equationResidueRestriction A B s v i).toLinearMap.comp (LinearMap.proj i)
  let F := (rB.restrictScalars A).comp R
  let G := D.comp rA
  have hFG : F = G := by
    apply equationLogCotangent_hom_ext K A L s
    · intro y
      have hR :
          R (equationLogCotangentRegular K A L s y) =
            equationLogCotangentRegular K B L t (KaehlerDifferential.map K K A B y) := by
        apply Subtype.ext
        change (equationLogCotangentRestriction K A B L s v hs (equationLogCotangentRegular K A L s y)).val = _
        rw [equationLogCotangentRestriction_val]
        exact (kaehlerDifferential_map_tower K A B L y).symm
      change rB (R (equationLogCotangentRegular K A L s y)) = D (rA (equationLogCotangentRegular K A L s y))
      rw [hR]
      simp [rA, rB]
    · intro j
      obtain ⟨w, hw⟩ := equationDLog_unit_mem_regular K B L (v j)
      have hR :
          R (equationLogCotangentGenerator K A L s j) =
            equationLogCotangentGenerator K B L t j - equationLogCotangentRegular K B L t w := by
        apply Subtype.ext
        change (equationLogCotangentRestriction K A B L s v hs (equationLogCotangentGenerator K A L s j)).val = _
        rw [equationLogCotangentRestriction_val]
        change equationDLog K A L (s j) = equationDLog K B L (t j) -
          KaehlerDifferential.map K K B L w
        rw [hw, show t j = (v j : B) * mappedEquation A B s j from rfl,
          equationDLog_mul K B L _ _ (v j).ne_zero (mappedEquation_ne_zero A B L s hs j),
          equationDLog_algebraMap K A B L]
        abel
      change rB (R (equationLogCotangentGenerator K A L s j)) = D (rA (equationLogCotangentGenerator K A L s j))
      rw [hR, map_sub]
      simp only [rA, rB, equationLogCotangentResidue_regular, sub_zero, equationLogCotangentResidue_generator]
      funext i
      change Ideal.Quotient.mk (Ideal.span {t i}) ((Pi.single j 1 : ι → B) i) =
        equationResidueRestriction A B s v i (Ideal.Quotient.mk (Ideal.span {s i}) ((Pi.single j 1 : ι → A) i))
      by_cases h : i = j
      · subst i
        simp [t]
      · simp [Pi.single_eq_of_ne h, t]
  exact congrFun (DFunLike.congr_fun hFG x) i

end

end Uniruledness.AbelianCover
