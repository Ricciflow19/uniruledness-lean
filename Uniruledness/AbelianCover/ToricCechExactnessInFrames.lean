import Mathlib.Tactic.Abel
import Uniruledness.AbelianCover.NegativeHLaurentCech
import Uniruledness.AbelianCover.ToricCechComplexInFrames

/-!
# Exactness on the chart rings of the toric Čech cover
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

/-- The two consecutive differentials are zero in the chosen local frames. -/
theorem toricCechDifferentialOne_comp_zero (R : Type*) [CommRing R]
    (d : InvariantDivisor) (c : ToricCechCochainZero R) (i j k : MaximalChart) :
    toricCechDifferentialOne R d (toricCechDifferentialZero R d c) i j k = 0 := by
  apply sectionOnTorus_injective R d i (cechCommonRays {i, j, k})
  simp only [toricCechDifferentialOne_toTorus, toricCechDifferentialZero_toTorus, map_zero]
  abel

theorem toricCechDifferentialTwo_comp_one (R : Type*) [CommRing R]
    (d : InvariantDivisor) (c : ToricCechCochainOne R) (i j k l : MaximalChart) :
    toricCechDifferentialTwo R d (toricCechDifferentialOne R d c) i j k l = 0 := by
  apply sectionOnTorus_injective R d i (cechCommonRays {i, j, k, l})
  simp only [toricCechDifferentialTwo_toTorus, toricCechDifferentialOne_toTorus, map_zero]
  abel

/-- A regular Laurent primitive gives a primitive in the specified chart
frames of an invariant Cartier divisor. -/
theorem toricCech_exact_one_of_Laurent (K : Type*) [Field K] (d : InvariantDivisor)
    (hLaurent : ∀ b : MaximalChart → MaximalChart → TorusRing K,
      (∀ x y z, b x z = b x y + b y z) →
      (∀ x y, b x y ∈ Set.range (sectionOnTorus K d x (cechCommonRays {x, y}))) →
      ∃ f : MaximalChart → TorusRing K,
        (∀ x, f x ∈ Set.range (sectionOnTorus K d x (cechCommonRays {x}))) ∧
        (∀ x y, b x y = f y - f x))
    (c : ToricCechCochainOne K) (hc : ∀ x y z, toricCechDifferentialOne K d c x y z = 0) :
    ∃ a : ToricCechCochainZero K, ∀ x y, toricCechDifferentialZero K d a x y = c x y := by
  let b (x y : MaximalChart) := sectionOnTorus K d x (cechCommonRays {x, y}) (c x y)
  have hb (x y z : MaximalChart) : b x z = b x y + b y z := by
    have h := toricCechDifferentialOne_toTorus K d c x y z
    rw [hc, map_zero] at h
    change 0 = b y z - b x z + b x y at h
    calc
      b x z = b x y + b y z - (b y z - b x z + b x y) := by abel
      _ = _ := by rw [← h, sub_zero]
  obtain ⟨f, hf, hPrim⟩ := hLaurent b hb (fun x y => ⟨c x y, rfl⟩)
  choose a ha using hf
  refine ⟨a, fun x y => ?_⟩
  apply sectionOnTorus_injective K d x (cechCommonRays {x, y})
  rw [toricCechDifferentialZero_toTorus, ha, ha]
  exact (hPrim x y).symm

/-- Negative multiples of H are Čech exact in degree one, expressed as
cochains of regular functions with the Cartier transition units. -/
theorem negativeHCechFrames_exact_one (K : Type*) [Field K] (k : ℤ) (hk : 0 < k)
    (c : ToricCechCochainOne K)
    (hc : ∀ x y z, toricCechDifferentialOne K (liftCoordinates ⟨0, 0, -k⟩) c x y z = 0) :
    ∃ a : ToricCechCochainZero K, ∀ x y,
      toricCechDifferentialZero K (liftCoordinates ⟨0, 0, -k⟩) a x y = c x y :=
  toricCech_exact_one_of_Laurent K _ (negativeHLaurentCechOne_exact K k hk) c hc

/-- Negative multiples of H are Čech exact in degree two in the local
Cartier frames on the toric affine intersections. -/
theorem negativeHCechFrames_exact_two (K : Type*) [Field K] (k : ℤ) (hk : 0 < k)
    (c : ToricCechCochainTwo K)
    (hc : ∀ w x y z, toricCechDifferentialTwo K (liftCoordinates ⟨0, 0, -k⟩) c w x y z = 0) :
    ∃ a : ToricCechCochainOne K, ∀ x y z,
      toricCechDifferentialOne K (liftCoordinates ⟨0, 0, -k⟩) a x y z = c x y z := by
  let d := liftCoordinates ⟨0, 0, -k⟩
  let b (x y z : MaximalChart) := sectionOnTorus K d x (cechCommonRays {x, y, z}) (c x y z)
  have hb (w x y z : MaximalChart) : b x y z - b w y z + b w x z - b w x y = 0 := by
    have h := toricCechDifferentialTwo_toTorus K d c w x y z
    change sectionOnTorus K d w (cechCommonRays {w, x, y, z})
      (toricCechDifferentialTwo K (liftCoordinates ⟨0, 0, -k⟩) c w x y z) = _ at h
    rw [hc, map_zero] at h
    exact h.symm
  obtain ⟨f, hf, hPrim⟩ := negativeHLaurentCechTwo_exact K k hk b hb (fun x y z => ⟨c x y z, rfl⟩)
  choose a ha using hf
  refine ⟨a, fun x y z => ?_⟩
  apply sectionOnTorus_injective K d x (cechCommonRays {x, y, z})
  rw [toricCechDifferentialOne_toTorus, ha, ha, ha]
  exact (hPrim x y z).symm

end Uniruledness.AbelianCover
