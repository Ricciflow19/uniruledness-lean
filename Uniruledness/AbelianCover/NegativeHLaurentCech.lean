import Uniruledness.AbelianCover.NegativeHCechLocalWeights
import Uniruledness.AbelianCover.NegativeHRelativeCechVanishing

/-!
# Assemble the weight primitives into Laurent-polynomial Čech primitives
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

private def weightAsRay (m : Character) : Ray := ⟨m 0, m 1, m 2⟩

private theorem weightAsRay_character (m : Character) :
    (![ (weightAsRay m).x, (weightAsRay m).y, (weightAsRay m).z ] : Character) = m := by
  funext i
  fin_cases i <;> rfl

/-- A Laurent polynomial is a section in a given local frame exactly
when each weight in its support is present on that Čech simplex. -/
theorem negativeHCech_regular_iff_support (K : Type*) [Field K]
    (k : ℤ) (J : Finset MaximalChart) {i : MaximalChart} (hi : i ∈ J) (f : TorusRing K) :
    f ∈ Set.range (sectionOnTorus K (liftCoordinates ⟨0, 0, -k⟩) i (cechCommonRays J)) ↔
      ∀ w ∈ f.coeff.support, J ∉ excludedCechFaces (negativeHBadRays k (weightAsRay w)) := by
  classical
  let d := liftCoordinates ⟨0, 0, -k⟩
  have hFace : cechCommonRays J ⊆ chartFacets i := fun a ha => mem_cechCommonRays.mp ha i hi
  have hWeight (w : Character) :
      (∀ a ∈ cechCommonRays J, 0 ≤ rayPairing a w + d a) ↔
        J ∉ excludedCechFaces (negativeHBadRays k (weightAsRay w)) := by
    have h := negativeHWeight_regular_on_cechOverlap K k (weightAsRay w) J hi
    rw [weightAsRay_character] at h
    rw [mem_range_sectionOnTorus_iff K _ hFace] at h
    have hOneSupport : (AddMonoidAlgebra.single w (1 : K) : TorusRing K).coeff.support = {w} := by
      ext m
      by_cases hm : m = w
      · subst m
        simp [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_single]
      · simp [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_single, hm, Ne.symm hm]
    simpa [hOneSupport, d] using h
  rw [mem_range_sectionOnTorus_iff K _ hFace]
  exact ⟨fun h w hw => (hWeight w).mp (h w hw), fun h w hw => (hWeight w).mpr (h w hw)⟩

private noncomputable def sumLaurentWeights (K : Type*) [Field K]
    (S : Finset Character) (f : Character → K) : TorusRing K :=
  ∑ w ∈ S, AddMonoidAlgebra.single w (f w)

private theorem coeff_sumLaurentWeights (K : Type*) [Field K]
    (S : Finset Character) (f : Character → K) (w : Character) :
    (sumLaurentWeights K S f).coeff w = if w ∈ S then f w else 0 := by
  classical
  rw [sumLaurentWeights, AddMonoidAlgebra.coeff_sum]
  simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, eq_comm]

/-- A finite Laurent expansion of a regular Čech edge cocycle admits
a regular primitive as soon as each weight has a relative primitive. -/
theorem toricLaurentCechOne_exact_of_weightPrimitives (K : Type*) [Field K]
    (k : ℤ)
    (hWeight : ∀ (m : Ray) (c : MaximalChart → MaximalChart → K),
      (∀ x y z, c x z = c x y + c y z) →
      (∀ x y, {x, y} ∈ excludedCechFaces (negativeHBadRays k m) → c x y = 0) →
      ∃ a : MaximalChart → K,
        (∀ x, {x} ∈ excludedCechFaces (negativeHBadRays k m) → a x = 0) ∧
        ∀ x y, c x y = a y - a x)
    (b : MaximalChart → MaximalChart → TorusRing K)
    (hb : ∀ x y z, b x z = b x y + b y z)
    (hReg : ∀ x y, b x y ∈ Set.range
      (sectionOnTorus K (liftCoordinates ⟨0, 0, -k⟩) x (cechCommonRays {x, y}))) :
    ∃ a : MaximalChart → TorusRing K,
      (∀ x, a x ∈ Set.range
        (sectionOnTorus K (liftCoordinates ⟨0, 0, -k⟩) x (cechCommonRays {x}))) ∧
      (∀ x y, b x y = a y - a x) := by
  classical
  have hScalar (w : Character) : ∃ a : MaximalChart → K,
      (∀ x, {x} ∈ excludedCechFaces (negativeHBadRays k (weightAsRay w)) → a x = 0) ∧
      ∀ x y, (b x y).coeff w = a y - a x := by
    refine hWeight (weightAsRay w) (fun x y => (b x y).coeff w) ?_ ?_
    · intro x y z
      exact congrArg (fun f : TorusRing K => f.coeff w) (hb x y z)
    · intro x y hEx
      by_contra hCoeff
      exact ((negativeHCech_regular_iff_support K k {x, y} (i := x) (by simp) (b x y)).mp
        (hReg x y) w (Finsupp.mem_support_iff.mpr hCoeff)) hEx
  choose a hA using hScalar
  let S : Finset Character :=
    (Finset.univ : Finset (MaximalChart × MaximalChart)).biUnion fun xy => (b xy.1 xy.2).coeff.support
  let f (x : MaximalChart) := sumLaurentWeights K S (fun w => a w x)
  refine ⟨f, ?_, ?_⟩
  · intro x
    apply (negativeHCech_regular_iff_support K k {x} (i := x) (Finset.mem_singleton_self x) _).mpr
    intro w hMem hEx
    have h := Finsupp.mem_support_iff.mp hMem
    apply h
    change (sumLaurentWeights K S (fun w => a w x)).coeff w = 0
    rw [coeff_sumLaurentWeights, (hA w).1 x hEx, ite_self]
  · intro x y
    apply AddMonoidAlgebra.coeff_injective
    ext w
    change (b x y).coeff w = (f y).coeff w - (f x).coeff w
    simp only [f, coeff_sumLaurentWeights]
    by_cases hw : w ∈ S
    · simpa only [hw, ↓reduceIte] using (hA w).2 x y
    · simp only [hw, ↓reduceIte, sub_self]
      by_contra hCoeff
      exact hw (Finset.mem_biUnion.mpr ⟨(x, y), Finset.mem_univ _, Finsupp.mem_support_iff.mpr hCoeff⟩)

/-- Every regular Laurent-polynomial edge cocycle for `-kH` has a
regular primitive on the maximal charts of the toric cover. -/
theorem negativeHLaurentCechOne_exact (K : Type*) [Field K]
    (k : ℤ) (hk : 0 < k) (b : MaximalChart → MaximalChart → TorusRing K)
    (hb : ∀ x y z, b x z = b x y + b y z)
    (hReg : ∀ x y, b x y ∈ Set.range
      (sectionOnTorus K (liftCoordinates ⟨0, 0, -k⟩) x (cechCommonRays {x, y}))) :
    ∃ a : MaximalChart → TorusRing K,
      (∀ x, a x ∈ Set.range
        (sectionOnTorus K (liftCoordinates ⟨0, 0, -k⟩) x (cechCommonRays {x}))) ∧
      (∀ x y, b x y = a y - a x) :=
  toricLaurentCechOne_exact_of_weightPrimitives K k
    (fun m c hc hZero => negativeHRelativeCechOne_exact k hk m c hc hZero) b hb hReg

/-- Every regular Laurent-polynomial degree-two cocycle for `-kH`
has a primitive regular on the pairwise intersections. -/
theorem negativeHLaurentCechTwo_exact (K : Type*) [Field K]
    (k : ℤ) (hk : 0 < k) (b : MaximalChart → MaximalChart → MaximalChart → TorusRing K)
    (hb : ∀ w x y z, b x y z - b w y z + b w x z - b w x y = 0)
    (hReg : ∀ x y z, b x y z ∈ Set.range
      (sectionOnTorus K (liftCoordinates ⟨0, 0, -k⟩) x (cechCommonRays {x, y, z}))) :
    ∃ a : MaximalChart → MaximalChart → TorusRing K,
      (∀ x y, a x y ∈ Set.range
        (sectionOnTorus K (liftCoordinates ⟨0, 0, -k⟩) x (cechCommonRays {x, y}))) ∧
      (∀ x y z, b x y z = a y z - a x z + a x y) := by
  classical
  have hScalar (w : Character) : ∃ a : MaximalChart → MaximalChart → K,
      (∀ x y, {x, y} ∈ excludedCechFaces (negativeHBadRays k (weightAsRay w)) → a x y = 0) ∧
      ∀ x y z, (b x y z).coeff w = a y z - a x z + a x y := by
    refine negativeHRelativeCechTwo_exact k hk (weightAsRay w) (fun x y z => (b x y z).coeff w) ?_ ?_
    · intro u x y z
      simpa using congrArg (fun f : TorusRing K => f.coeff w) (hb u x y z)
    · intro x y z hEx
      by_contra hCoeff
      exact ((negativeHCech_regular_iff_support K k {x, y, z} (i := x) (by simp) (b x y z)).mp
        (hReg x y z) w (Finsupp.mem_support_iff.mpr hCoeff)) hEx
  choose a hA using hScalar
  let S : Finset Character :=
    (Finset.univ : Finset (MaximalChart × MaximalChart × MaximalChart)).biUnion
      fun xyz => (b xyz.1 xyz.2.1 xyz.2.2).coeff.support
  let f (x y : MaximalChart) := sumLaurentWeights K S (fun w => a w x y)
  refine ⟨f, ?_, ?_⟩
  · intro x y
    apply (negativeHCech_regular_iff_support K k {x, y} (i := x) (by simp) _).mpr
    intro w hMem hEx
    have h := Finsupp.mem_support_iff.mp hMem
    apply h
    change (sumLaurentWeights K S (fun w => a w x y)).coeff w = 0
    rw [coeff_sumLaurentWeights, (hA w).1 x y hEx, ite_self]
  · intro x y z
    apply AddMonoidAlgebra.coeff_injective
    ext w
    change (b x y z).coeff w = (f y z).coeff w - (f x z).coeff w + (f x y).coeff w
    simp only [f, coeff_sumLaurentWeights]
    by_cases hw : w ∈ S
    · simpa only [hw, ↓reduceIte] using (hA w).2 x y z
    · simp only [hw, ↓reduceIte, sub_self, zero_add]
      by_contra hCoeff
      exact hw (Finset.mem_biUnion.mpr ⟨(x, y, z), Finset.mem_univ _, Finsupp.mem_support_iff.mpr hCoeff⟩)

end Uniruledness.AbelianCover
