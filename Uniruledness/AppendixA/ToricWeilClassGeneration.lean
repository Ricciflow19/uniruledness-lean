import Uniruledness.AppendixA.AffineChartRegularFunctions
import Uniruledness.AppendixA.ToricCharacterOrders
import Uniruledness.AppendixA.ToricInvariantWeilClasses
import Uniruledness.AppendixA.ToricTorusPrincipalDivisors

/-!
# The geometric Weil divisor class group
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

set_option backward.isDefEq.respectTransparency false in
/-- An invariant divisor is principal exactly when it is the divisor of a character. -/
theorem invariantWeilClass_eq_zero_iff (d : InvariantDivisor) :
    invariantWeilClass K d = 0 ↔ ∃ m : Ray, d = characterDivisor m := by
  classical
  refine ⟨?_, fun ⟨m, hm⟩ => hm.symm ▸ invariantWeilClass_character K m⟩
  intro hd
  let W : ToricWeilDivisor K := ∑ a : Fin 6, d a • toricRayWeilDivisor K a
  let q := QuotientAddGroup.mk' (principalWeilDivisor (X := toricScheme K)).range
  have hq : q W = invariantWeilClass K d := by
    rw [invariantWeilClass_eq_sum]
    simp only [W, map_sum, map_zsmul, toricRayWeilClass, q]
  obtain ⟨g, hg⟩ := (QuotientAddGroup.eq_zero_iff W).mp (hq.trans hd)
  have hOrd (x : toricScheme K) :
      Scheme.ord (g.toMul : (toricScheme K).functionField) x = weilCoefficient K x W :=
    congrArg (weilCoefficient K x) hg
  have hTorus (x : toricScheme K) (hx : x ∈ Set.range (torusInclusion K)) :
      weilCoefficient K x W = 0 := by
    simp only [W, map_sum, map_zsmul, rayWeilCoefficient]
    apply Finset.sum_eq_zero
    intro a _
    have hne : x ≠ toricRayPrime K a := fun h =>
      (mem_torus_iff_avoids_rayBoundaries K x).mp hx a
        (h.symm ▸ (toricRayPrime_mem_boundary_iff K a a).mpr rfl)
    simp [hne]
  let A := CommRingCat.of (ChartRing K ∅)
  let f : Spec A ⟶ toricScheme K := torusInclusion K
  let _ : IsOpenImmersion f := torusInclusion_isOpenImmersion K
  let _ : IsIntegral (Spec A) := faceScheme_isIntegral K ∅
  let _ : UniqueFactorizationMonoid A := torusChart_uniqueFactorization K
  obtain ⟨z, hz⟩ := exists_affineUnit_of_zero_orders f g.toMul (fun p _ =>
    (hOrd (f p)).trans (hTorus (f p) ⟨p, rfl⟩))
  obtain ⟨m, hm⟩ := chartMonomialUnit_surjective K (s := ∅) z
  change affineChartFunctionFieldMap f (z : ChartRing K ∅) = _ at hz
  rw [← hm, chartMonomialUnit_val] at hz
  refine ⟨⟨m.exponent 0, m.exponent 1, m.exponent 2⟩, ?_⟩
  funext a
  change d a = rayPairing a m.exponent
  have hCoeff : weilCoefficient K (toricRayPrime K a) W = d a := by
    simp only [W, map_sum, map_zsmul, rayWeilCoefficient]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hne
      have hn : toricRayPrime K a ≠ toricRayPrime K b := fun he =>
        hne (toricRayPrime_injective K he).symm
      simp [hn]
    · simp
  have hWeight := torusMonomial_order_ray K
    ⟨m.exponent, fun b hb => le_of_eq (m.vanishes b hb).symm⟩ m.scalar.ne_zero a
  rw [hz, hOrd, hCoeff] at hWeight
  exact hWeight

/-- The lattice map with columns given by the geometric classes of P, Q, and H. -/
noncomputable def weilClassOfCoordinates : Character →+ WeilDivisorClassGroup (X := toricScheme K) where
  toFun p := p 0 • toricRayWeilClass K 2 +
    p 1 • (toricRayWeilClass K 1 + toricRayWeilClass K 5) + p 2 • toricRayWeilClass K 5
  map_zero' := by simp
  map_add' p q := by
    simp only [Pi.add_apply, add_zsmul]
    abel

theorem weilClassOfCoordinates_eq_lift (p : Character) :
    weilClassOfCoordinates K p = invariantWeilClass K (liftCoordinates ⟨p 0, p 1, p 2⟩) := by
  rw [invariantWeilClass_eq_coordinates, classCoordinates_lift]
  rfl

theorem weilClassOfCoordinates_injective : Function.Injective (weilClassOfCoordinates K) := by
  intro p q hpq
  let r := p - q
  have hr : weilClassOfCoordinates K r = 0 := by
    change weilClassOfCoordinates K (p - q) = 0
    rw [map_sub, hpq, sub_self]
  rw [weilClassOfCoordinates_eq_lift] at hr
  obtain ⟨m, hm⟩ := (invariantWeilClass_eq_zero_iff K _).mp hr
  have h : (⟨r 0, r 1, r 2⟩ : Ray) = ⟨0, 0, 0⟩ := by
    rw [← classCoordinates_lift ⟨r 0, r 1, r 2⟩, hm, classCoordinates_characterDivisor]
  apply sub_eq_zero.mp
  change r = 0
  funext i
  fin_cases i
  · exact congrArg Ray.x h
  · exact congrArg Ray.y h
  · exact congrArg Ray.z h

/-- The geometric Weil divisor class group has the integral basis P, Q, H. -/
noncomputable def geometricWeilClassEquiv :
    Character ≃+ WeilDivisorClassGroup (X := toricScheme K) :=
  AddEquiv.ofBijective (weilClassOfCoordinates K) ⟨weilClassOfCoordinates_injective K, by
    intro c
    obtain ⟨p, hp⟩ := exists_weilClass_coordinates K c
    exact ⟨![p.x, p.y, p.z], hp.symm⟩⟩

end Uniruledness.AppendixA
