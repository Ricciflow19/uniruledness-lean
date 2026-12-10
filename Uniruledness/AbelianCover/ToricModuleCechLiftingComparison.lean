import Uniruledness.AbelianCover.ToricModuleCechExactness

/-!
# Using toric Čech primitives in the intrinsic sheaf gluing criterion
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

universe u

private noncomputable def changeSectionOpen {X : Scheme.{u}} (M : X.Modules)
    {U V : X.Opens} (h : U = V) : Γ(M, V) ≃+ Γ(M, U) :=
  let p := M.presheaf.map (eqToHom h).op
  AddEquiv.ofBijective p.hom (ConcreteCategory.bijective_of_isIso p)

private theorem changeSectionOpen_restrict {X : Scheme.{u}} (M : X.Modules)
    {U₁ U₂ V₁ V₂ : X.Opens} (hU : U₁ = U₂) (hV : V₁ = V₂) (h₁ : U₁ ≤ V₁) (h₂ : U₂ ≤ V₂)
    (x : Γ(M, V₂)) :
    changeSectionOpen M hU (moduleRes M h₂ x) =
      moduleRes M h₁ (changeSectionOpen M hV x) := by
  subst U₂
  subst V₂
  simp [changeSectionOpen]

set_option maxHeartbeats 4200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The exactness of the toric Čech complex indexed by finite intersections
gives the first Čech exactness used to glue sections in the sheaf category. -/
theorem toricModuleCechOneExact_of_section_complex (K : Type u) [Field K]
    (M : (toricScheme K).Modules)
    (hExact : ∀ b : ToricModuleCechOne K M,
      (∀ i j k, toricModuleCechDifferentialOne K b i j k = 0) →
      ∃ a : ToricModuleCechZero K M, ∀ i j, toricModuleCechDifferentialZero K a i j = b i j) :
    ModuleCechOneExact (toricCechChartOpen K) M := by
  let U := toricCechChartOpen K
  have e₁ (i : MaximalChart) : ({i} : Finset MaximalChart).inf U = U i := by simp
  have e₂ (i j : MaximalChart) : ({i, j} : Finset MaximalChart).inf U = U i ⊓ U j := by simp
  have e₃ (i j k : MaximalChart) : ({i, j, k} : Finset MaximalChart).inf U = U i ⊓ U j ⊓ U k := by
    simp [inf_assoc]
  intro b hb
  let b' : ToricModuleCechOne K M := fun i j => changeSectionOpen M (e₂ i j) (b i j)
  have hb' (i j k : MaximalChart) : toricModuleCechDifferentialOne K b' i j k = 0 := by
    let e := changeSectionOpen M (e₃ i j k)
    have h := congrArg e (hb i j k)
    have hijk : moduleRes M (cechOpen_le K (show ({i, k} : Finset MaximalChart) ⊆ {i, j, k} by simp)) (b' i k) =
        moduleRes M (cechOpen_le K (show ({i, j} : Finset MaximalChart) ⊆ {i, j, k} by simp)) (b' i j) +
        moduleRes M (cechOpen_le K (show ({j, k} : Finset MaximalChart) ⊆ {i, j, k} by simp)) (b' j k) := by
      dsimp only [e] at h
      rw [map_add, changeSectionOpen_restrict M (e₃ i j k) (e₂ i k)
          (cechOpen_le K (show ({i, k} : Finset MaximalChart) ⊆ {i, j, k} by simp)),
        changeSectionOpen_restrict M (e₃ i j k) (e₂ i j)
          (cechOpen_le K (show ({i, j} : Finset MaximalChart) ⊆ {i, j, k} by simp)),
        changeSectionOpen_restrict M (e₃ i j k) (e₂ j k)
          (cechOpen_le K (show ({j, k} : Finset MaximalChart) ⊆ {i, j, k} by simp))] at h
      exact h
    unfold toricModuleCechDifferentialOne
    rw [hijk]
    abel
  obtain ⟨a', ha'⟩ := hExact b' hb'
  let a (i : MaximalChart) : Γ(M, U i) := (changeSectionOpen M (e₁ i)).symm (a' i)
  have hCoord (i : MaximalChart) : changeSectionOpen M (e₁ i) (a i) = a' i :=
    (changeSectionOpen M (e₁ i)).apply_symm_apply (a' i)
  refine ⟨a, fun i j => ?_⟩
  apply (changeSectionOpen M (e₂ i j)).injective
  rw [map_sub, changeSectionOpen_restrict M (e₂ i j) (e₁ j)
      (cechOpen_le K (show ({j} : Finset MaximalChart) ⊆ {i, j} by simp)),
    changeSectionOpen_restrict M (e₂ i j) (e₁ i)
      (cechOpen_le K (show ({i} : Finset MaximalChart) ⊆ {i, j} by simp)), hCoord, hCoord]
  exact (ha' i j).symm

/-- Every geometric character line has the exactness needed by the section lifting criterion. -/
theorem branchCharacterLine_moduleCechOneExact (K : Type u) [Field K] (a : CoverCharacter) :
    ModuleCechOneExact (toricCechChartOpen K) (cocycleGluedModule K
      (divisorUnitCocycle K (branchCharacterDivisor a))) :=
  toricModuleCechOneExact_of_section_complex K _ (branchCharacterModuleCech_exact_one K a)

end Uniruledness.AbelianCover
