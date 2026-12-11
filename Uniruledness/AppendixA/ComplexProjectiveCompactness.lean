import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Projectivization

/-!
# Compactness of complex projective space from normalized homogeneous vectors
-/

namespace Uniruledness.AppendixA

open Metric Set
open scoped LinearAlgebra.Projectivization

noncomputable section

variable (I : Type) [Fintype I]

private abbrev V := I → ℂ
private abbrev S := sphere (0 : V I) 1

private theorem norm_on_unitSphere (v : S I) : ‖(v : V I)‖ = 1 := by
  simpa only [mem_sphere, dist_zero_right] using v.property

private theorem unitSphere_ne_zero (v : S I) : (v : V I) ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_on_unitSphere]; exact one_ne_zero)

/-- The usual projection of the unit sphere onto complex projective space. -/
def complexProjectiveSphereMap (v : S I) : ℙ ℂ (V I) :=
  Projectivization.mk ℂ v.val (unitSphere_ne_zero I v)

theorem complexProjectiveSphereMap_continuous :
    Continuous (complexProjectiveSphereMap I) :=
  Projectivization.continuous_mk continuous_subtype_val (unitSphere_ne_zero I)

set_option backward.isDefEq.respectTransparency false in
/-- Each homogeneous line has a representative on the unit sphere. -/
theorem complexProjectiveSphereMap_surjective :
    Function.Surjective (complexProjectiveSphereMap I) := by
  intro x
  let w : V I := x.rep
  have hw : w ≠ 0 := x.rep_ne_zero
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  let s : ℂ := ‖w‖
  have hs : s ≠ 0 := Complex.ofReal_ne_zero.mpr hn
  let v : V I := s⁻¹ • w
  have hv : ‖v‖ = 1 := by
    rw [show v = s⁻¹ • w from rfl, norm_smul, norm_inv]
    change ‖(‖w‖ : ℂ)‖⁻¹ * ‖w‖ = 1
    rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w), inv_mul_cancel₀ hn]
  let u : S I := ⟨v, by simpa only [mem_sphere, dist_zero_right] using hv⟩
  refine ⟨u, ?_⟩
  have h : complexProjectiveSphereMap I u = Projectivization.mk ℂ w hw :=
    (Projectivization.mk_eq_mk_iff' ℂ v w (unitSphere_ne_zero I u) hw).mpr ⟨s⁻¹, rfl⟩
  exact h.trans (Projectivization.mk_rep x)

/-- Complex projective space with its quotient topology is compact. -/
theorem complexProjectivization_compactSpace : CompactSpace (ℙ ℂ (V I)) := by
  letI : ProperSpace (V I) := FiniteDimensional.proper ℂ (V I)
  letI : CompactSpace (S I) := (isCompact_iff_compactSpace.mp (isCompact_sphere (0 : V I) 1))
  exact Function.Surjective.compactSpace (complexProjectiveSphereMap_continuous I)
    (complexProjectiveSphereMap_surjective I)

end

end Uniruledness.AppendixA
