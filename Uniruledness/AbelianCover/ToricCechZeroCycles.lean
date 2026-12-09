import Uniruledness.AbelianCover.BranchCharacterGlobalSections
import Uniruledness.AbelianCover.ToricCechComplexInFrames

/-!
# Global Laurent sections from closed toric Čech zero-cochains
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

variable (R : Type*) [CommRing R]

set_option backward.isDefEq.respectTransparency false in
/-- A closed zero-cochain defines the same global Laurent section on
each of the eight chart frames. -/
theorem toricCechZero_exists_section (d : InvariantDivisor) (c : ToricCechCochainZero R)
    (hc : toricCechDifferentialZero R d c = 0) :
    ∃ σ : ToricSection R d, ∀ i : MaximalChart,
      sectionOnTorus R d i (cechCommonRays {i}) (c i) = σ.toTorus := by
  let f := sectionOnTorus R d 0 (cechCommonRays {0}) (c 0)
  have hEq (i : MaximalChart) : sectionOnTorus R d i (cechCommonRays {i}) (c i) = f := by
    have h := toricCechDifferentialZero_toTorus R d c 0 i
    simp only [hc, Pi.zero_apply, map_zero] at h
    exact sub_eq_zero.mp h.symm
  have hWeights (m : Character) (hm : m ∈ f.coeff.support) (a : Fin 6) : 0 ≤ rayPairing a m + d a := by
    obtain ⟨i, hi⟩ := exists_maximalChart_ray a
    have hs : cechCommonRays ({i} : Finset MaximalChart) ⊆ chartFacets i :=
      fun b hb => mem_cechCommonRays.mp hb i (by simp)
    exact (mem_range_sectionOnTorus_iff R d hs f).mp ⟨c i, hEq i⟩ m hm a (by simpa using hi)
  obtain ⟨σ, hσ⟩ := (ToricSection.mem_range_toTorus_iff (R := R) (d := d) f).mpr hWeights
  exact ⟨σ, fun i => (hEq i).trans hσ.symm⟩

theorem negativeHCechZero_cocycle_eq_zero (k : ℤ) (hk : 0 < k) (c : ToricCechCochainZero R)
    (hc : toricCechDifferentialZero R (liftCoordinates ⟨0, 0, -k⟩) c = 0) : c = 0 := by
  let d := liftCoordinates ⟨0, 0, -k⟩
  obtain ⟨σ, hσ⟩ := toricCechZero_exists_section R d c hc
  have hn := negativeHToricSection_toTorus_eq_zero R k hk σ
  funext i
  apply sectionOnTorus_injective R d i (cechCommonRays {i})
  rw [hσ i, hn, Pi.zero_apply, map_zero]

private theorem sectionOnTorus_zero_constant (i : MaximalChart) (s : Finset (Fin 6)) (a : R) :
    sectionOnTorus R 0 i s (algebraMap R (ChartRing R s) a) = AddMonoidAlgebra.single 0 a := by
  have h := divisorLocalCharacter_eq_of_zero_on_chart (0 : InvariantDivisor) i (fun _ _ => rfl)
  change sectionOnTorus R 0 i s (AddMonoidAlgebra.single 0 a) = _
  simp [sectionWeight, h]

/-- The closed zero-cochains of the untwisted Cartier complex are exactly
the same ground scalar on every chart. -/
theorem toricTrivialCechZero_closed_iff (c : ToricCechCochainZero R) :
    toricCechDifferentialZero R 0 c = 0 ↔
      ∃ a : R, ∀ i : MaximalChart, c i = algebraMap R (ChartRing R (cechCommonRays {i})) a := by
  constructor
  · intro hc
    obtain ⟨σ, hσ⟩ := toricCechZero_exists_section R 0 c hc
    refine ⟨σ.toTorus.coeff 0, fun i => ?_⟩
    apply sectionOnTorus_injective R 0 i (cechCommonRays {i})
    exact (hσ i).trans ((toricStructureSection_toTorus_constant R σ).trans
      (sectionOnTorus_zero_constant R i (cechCommonRays {i}) _).symm)
  · rintro ⟨a, ha⟩
    funext i j
    apply sectionOnTorus_injective R 0 i (cechCommonRays {i, j})
    simp only [toricCechDifferentialZero_toTorus, Pi.zero_apply, map_zero, ha,
      sectionOnTorus_zero_constant, sub_self]

end Uniruledness.AbelianCover
