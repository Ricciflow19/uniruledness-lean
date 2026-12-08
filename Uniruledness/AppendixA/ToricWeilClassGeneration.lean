import Uniruledness.AppendixA.ToricInvariantWeilClasses
import Uniruledness.AppendixA.ToricTorusPrincipalDivisors

/-!
# Generators for the geometric Weil divisor class group
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory Order

universe u

variable (K : Type u) [Field K]

local instance weilGeneration_integral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

local instance weilGeneration_noetherian : IsNoetherian (toricScheme K) := by
  let _ := toricStructureMap_smooth K
  let _ := LocallyOfFiniteType.isLocallyNoetherian (toricStructureMap K)
  let _ := toricScheme_compactSpace K
  exact AlgebraicGeometry.IsNoetherian.mk

private noncomputable abbrev ToricWeilDivisor := AlgebraicCycle.weilDivisors (toricScheme K) ℤ

private noncomputable def weilCoefficient (x : toricScheme K) : ToricWeilDivisor K →+ ℤ where
  toFun D := D.val x
  map_zero' := rfl
  map_add' _ _ := rfl

open Classical in
private theorem rayWeilCoefficient (a : Fin 6) (x : toricScheme K) :
    weilCoefficient K x (toricRayWeilDivisor K a) = if x = toricRayPrime K a then 1 else 0 := by
  exact Function.locallyFinsuppWithin.single_apply

private theorem exists_principal_correction (D : ToricWeilDivisor K) :
    ∃ C : ToricWeilDivisor K, C ∈ (principalWeilDivisor (X := toricScheme K)).range ∧
      ∀ x ∈ Set.range (torusInclusion K), weilCoefficient K x C = weilCoefficient K x D := by
  classical
  let s := D.val.finite_support.toFinset.filter (fun x => x ∈ Set.range (torusInclusion K))
  have hs (x : toricScheme K) : x ∈ s ↔ weilCoefficient K x D ≠ 0 ∧ x ∈ Set.range (torusInclusion K) := by
    simp only [s, Finset.mem_filter, Set.Finite.mem_toFinset]
    rfl
  have hGen (x : s) : ∃ g : (toricScheme K).functionFieldˣ, ∀ y ∈ Set.range (torusInclusion K),
      weilCoefficient K y (principalWeilDivisor (Additive.ofMul g)) = if y = (x : toricScheme K) then 1 else 0 := by
    have hx := (hs x).mp x.property
    have hD : D.val.IsWeilDivisor := AlgebraicCycle.mem_weilDivisors.mp D.property
    exact exists_principalWeilDivisor_on_torus K x hx.2 (hD.coheight_eq_one hx.1)
  choose f hf using hGen
  let C : ToricWeilDivisor K :=
    ∑ x : s, weilCoefficient K x D • principalWeilDivisor (Additive.ofMul (f x))
  refine ⟨C, ?_, ?_⟩
  · apply sum_mem
    intro x _
    have h : principalWeilDivisor (Additive.ofMul (f x)) ∈
        (principalWeilDivisor (X := toricScheme K)).range :=
      ⟨Additive.ofMul (f x), rfl⟩
    exact zsmul_mem h _
  · intro y hy
    have hEval : weilCoefficient K y C = ∑ x : s, if y = (x : toricScheme K) then
        weilCoefficient K x D else 0 := by
      simp only [C, map_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [map_zsmul, hf x y hy]
      split <;> simp
    rw [hEval]
    by_cases hys : y ∈ s
    · let y₀ : s := ⟨y, hys⟩
      rw [Finset.sum_eq_single y₀]
      · simp [y₀]
      · intro x hx hne
        have h : y ≠ (x : toricScheme K) := fun he => hne (Subtype.ext he.symm)
        simp [h]
      · simp
    · have hD : weilCoefficient K y D = 0 := by
        by_contra hn
        exact hys ((hs y).mpr ⟨hn, hy⟩)
      rw [hD]
      apply Finset.sum_eq_zero
      intro x _
      have h : y ≠ (x : toricScheme K) := fun he => hys (he.symm ▸ x.property)
      simp [h]

private theorem sum_rayDivisors_eq_of_avoids_torus (D : ToricWeilDivisor K)
    (hD : ∀ x ∈ Set.range (torusInclusion K), weilCoefficient K x D = 0) :
    D = ∑ a : Fin 6, weilCoefficient K (toricRayPrime K a) D • toricRayWeilDivisor K a := by
  classical
  have hSupport (x : toricScheme K) (hx : weilCoefficient K x D ≠ 0) :
      ∃ a : Fin 6, x = toricRayPrime K a := by
    have h : ∃ a : Fin 6, x ∈ rayBoundarySet K a := by
      by_contra! h
      exact hx (hD x ((mem_torus_iff_avoids_rayBoundaries K x).mpr h))
    obtain ⟨a, ha⟩ := h
    have hd : D.val.IsWeilDivisor := AlgebraicCycle.mem_weilDivisors.mp D.property
    exact ⟨a, eq_toricRayPrime_of_mem_boundary K a x ha (hd.coheight_eq_one hx)⟩
  apply Subtype.ext
  apply Function.locallyFinsuppWithin.ext
  intro x
  change weilCoefficient K x D =
    weilCoefficient K x (∑ a : Fin 6, weilCoefficient K (toricRayPrime K a) D • toricRayWeilDivisor K a)
  simp only [map_sum, map_zsmul, rayWeilCoefficient]
  by_cases h : ∃ a : Fin 6, x = toricRayPrime K a
  · obtain ⟨a, rfl⟩ := h
    rw [Finset.sum_eq_single a]
    · simp
    · intro b hb hne
      have hn : toricRayPrime K a ≠ toricRayPrime K b :=
        fun he => hne ((toricRayPrime_injective K he).symm)
      simp [hn]
    · simp
  · have hz : weilCoefficient K x D = 0 := by
      by_contra hn
      exact h (hSupport x hn)
    rw [hz]
    symm
    apply Finset.sum_eq_zero
    intro a _
    have hn : x ≠ toricRayPrime K a := fun he => h ⟨a, he⟩
    simp [hn]

/-- Every geometric Weil divisor class is represented by an invariant divisor. -/
theorem invariantWeilClass_surjective : Function.Surjective (invariantWeilClass K) := by
  let p := QuotientAddGroup.mk' (principalWeilDivisor (X := toricScheme K)).range
  intro c
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk'_surjective (principalWeilDivisor (X := toricScheme K)).range c
  obtain ⟨C, hC, hEq⟩ := exists_principal_correction K D
  let E := D - C
  let d : InvariantDivisor := fun a => weilCoefficient K (toricRayPrime K a) E
  have hE (x : toricScheme K) (hx : x ∈ Set.range (torusInclusion K)) :
      weilCoefficient K x E = 0 := by simp only [E, map_sub, hEq x hx, sub_self]
  have hC0 : p C = 0 := (QuotientAddGroup.eq_zero_iff C).mpr hC
  refine ⟨d, ?_⟩
  calc
    invariantWeilClass K d = ∑ a : Fin 6, d a • toricRayWeilClass K a :=
      invariantWeilClass_eq_sum K d
    _ = p E := by
      rw [sum_rayDivisors_eq_of_avoids_torus K E hE, map_sum]
      simp only [map_zsmul, d, toricRayWeilClass, p]
    _ = p D := by simp only [E, map_sub, hC0, sub_zero]

/-- The three classes corresponding to P, Q, and H generate the geometric Weil class group. -/
theorem exists_weilClass_coordinates (c : WeilDivisorClassGroup (X := toricScheme K)) :
    ∃ p : Ray, c = p.x • toricRayWeilClass K 2 +
      p.y • (toricRayWeilClass K 1 + toricRayWeilClass K 5) + p.z • toricRayWeilClass K 5 := by
  obtain ⟨d, rfl⟩ := invariantWeilClass_surjective K c
  exact ⟨classCoordinates d, invariantWeilClass_eq_coordinates K d⟩

end Uniruledness.AppendixA
