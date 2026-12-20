import Uniruledness.AbelianCover.ToricRealSignFixedDecomposition
import Uniruledness.AbelianCover.InvolutionQuotientTopology
import Uniruledness.AbelianCover.NormalizationRealIncidenceDeformation

/-!
# The compact real toric cylinder and its sign-reflection orbit space
-/

namespace Uniruledness.AbelianCover

open Set Function Topology Uniruledness.AppendixA
open scoped LinearAlgebra.Projectivization

noncomputable section

private abbrev R := ↥toricRealPoints

/-- The actual compact cylinder used for the unoriented toric filling. -/
abbrev ToricRealCylinder := R × Set.Icc (-1 : ℝ) 1

/-- Sign reflection on the toric factor together with time reversal on the compact interval. -/
def toricRealCylinderSign (p : ToricRealCylinder) : ToricRealCylinder :=
  (toricRealSignInvolution p.1, ⟨-p.2.val, ⟨by linarith [p.2.property.2], by linarith [p.2.property.1]⟩⟩)

theorem toricRealCylinderSign_involutive : Involutive toricRealCylinderSign := by
  intro p
  apply Prod.ext (toricRealSignInvolution_involutive p.1)
  exact Subtype.ext (neg_neg p.2.val)

theorem toricRealCylinderSign_continuous : Continuous toricRealCylinderSign :=
  (toricRealSignInvolution_continuous.comp continuous_fst).prodMk
    ((continuous_subtype_val.comp continuous_snd).neg.subtype_mk _)

/-- The cylinder has the actual compact product topology. -/
theorem toricRealCylinder_compactSpace : CompactSpace ToricRealCylinder := by
  letI : CompactSpace toricComplexPoints :=
    normalizationComplexProjection_surjective.compactSpace normalizationComplexProjection_continuous
  letI : CompactSpace R := isCompact_iff_compactSpace.mp toricRealPoints_isClosed.isCompact
  letI : CompactSpace (Set.Icc (-1 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  infer_instance

local instance : T2Space (ℙ ℂ (ToricHomogeneousIndex → ℂ)) := complexProjectivization_t2Space ToricHomogeneousIndex

/-- The compact Hausdorff orbit space of the sign-reflection cylinder. -/
abbrev ToricRealCylinderOrbit := InvolutionOrbitSpace toricRealCylinderSign toricRealCylinderSign_involutive

def toricRealCylinderOrbitProjection : ToricRealCylinder → ToricRealCylinderOrbit :=
  involutionOrbitMap toricRealCylinderSign toricRealCylinderSign_involutive

theorem toricRealCylinderOrbit_compactSpace : CompactSpace ToricRealCylinderOrbit := by
  letI := toricRealCylinder_compactSpace
  exact involutionOrbitSpace_compactSpace toricRealCylinderSign toricRealCylinderSign_involutive

theorem toricRealCylinderOrbit_t2Space : T2Space ToricRealCylinderOrbit :=
  involutionOrbitSpace_t2Space toricRealCylinderSign toricRealCylinderSign_involutive toricRealCylinderSign_continuous

/-- The cylinder involution has as fixed set exactly the two real divisors
and the isolated toric vertex, at the central time. -/
theorem toricRealCylinderSign_fixed_iff (p : ToricRealCylinder) :
    toricRealCylinderSign p = p ↔
      p.2.val = 0 ∧ p.1 ∈ toricRealRayDivisor 0 ∪ toricRealRayDivisor 5 ∪ {toricRealSignIsolatedPoint} := by
  constructor
  · intro h
    have h₁ : toricRealSignInvolution p.1 = p.1 := congrArg Prod.fst h
    have h₂ : -p.2.val = p.2.val := congrArg (fun x : ToricRealCylinder => x.2.val) h
    refine ⟨by linarith, ?_⟩
    rw [← toricRealSignInvolution_fixedSet]
    exact h₁
  · rintro ⟨h₀, hF⟩
    apply Prod.ext
    · change toricRealSignInvolution p.1 = p.1
      rw [← toricRealSignInvolution_fixedSet] at hF
      exact hF
    · apply Subtype.ext
      change -p.2.val = p.2.val
      rw [h₀, neg_zero]

/-- The two outer cylinder boundary faces are identified with each other,
and the positive-time boundary face injects into the quotient. -/
theorem toricRealCylinderOrbitProjection_positiveBoundary_injective :
    Injective (fun y : R => toricRealCylinderOrbitProjection (y, ⟨1, by norm_num⟩)) := by
  intro y z h
  rcases (involutionOrbitMap_eq_iff toricRealCylinderSign toricRealCylinderSign_involutive
    (y, ⟨1, by norm_num⟩) (z, ⟨1, by norm_num⟩)).mp h with h' | h'
  · exact (congrArg Prod.fst h').symm
  · have hf := congrArg (fun p : ToricRealCylinder => p.2.val) h'
    change (1 : ℝ) = -1 at hf
    norm_num at hf

end

end Uniruledness.AbelianCover
