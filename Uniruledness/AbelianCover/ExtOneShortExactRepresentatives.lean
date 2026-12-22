import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives

/-!
# Representing first Ext classes by short exact sequences
-/

namespace Uniruledness.AbelianCover

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
/-- With enough injectives, each `Ext¹` class is the class of an actual short
exact sequence. Pull back the cokernel sequence of an injective embedding. -/
theorem extOne_exists_shortExact [EnoughInjectives C] {P M : C} (ξ : Ext P M 1) :
    ∃ (E : C) (l : M ⟶ E) (r : E ⟶ P) (z : l ≫ r = 0)
      (h : (ShortComplex.mk l r z).ShortExact), h.extClass = ξ := by
  let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι M))
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
  obtain ⟨z, hz⟩ := Ext.covariant_sequence_exact₁ P hS ξ (Ext.eq_zero_of_injective _) (n₀ := 0) rfl
  obtain ⟨a, ha⟩ := (Ext.mk₀_bijective P S.X₃).surjective z
  let E := pullback S.g a
  let p : E ⟶ S.X₂ := pullback.fst S.g a
  let r : E ⟶ P := pullback.snd S.g a
  let l : M ⟶ E := pullback.lift S.f 0 (by rw [S.zero, zero_comp])
  have hl : l ≫ p = S.f := pullback.lift_fst _ _ _
  have hzero : l ≫ r = 0 := pullback.lift_snd _ _ _
  letI : Mono S.f := hS.mono_f
  letI : Mono l := by
    constructor
    intro W x y hxy
    apply (cancel_mono S.f).mp
    rw [← hl, ← Category.assoc, ← Category.assoc, hxy]
  letI : Epi S.g := hS.epi_g
  letI : Epi r := inferInstanceAs (Epi (pullback.snd S.g a))
  let S' := ShortComplex.mk l r hzero
  have hKernel : IsLimit (KernelFork.ofι l hzero) := by
    apply KernelFork.IsLimit.ofι'
    intro W t ht
    have htp : (t ≫ p) ≫ S.g = 0 := by
      rw [Category.assoc, show p ≫ S.g = r ≫ a from pullback.condition, ← Category.assoc, ht, zero_comp]
    let q := hS.fIsKernel.lift (KernelFork.ofι (t ≫ p) htp)
    have hq : q ≫ S.f = t ≫ p := hS.fIsKernel.fac (KernelFork.ofι (t ≫ p) htp) WalkingParallelPair.zero
    refine ⟨q, pullback.hom_ext ?_ ?_⟩
    · rw [Category.assoc, hl, hq]
    · rw [Category.assoc, hzero, comp_zero, ht]
  have hS' : S'.ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel S' hKernel }
  let m : S' ⟶ S :=
    { τ₁ := 𝟙 M
      τ₂ := p
      τ₃ := a
      comm₁₂ := by simpa [S'] using hl.symm
      comm₂₃ := by exact pullback.condition (f := S.g) (g := a) }
  have hCompat : hS'.extClass = (Ext.mk₀ a).comp hS.extClass rfl := by
    have h := ShortComplex.ShortExact.extClass_naturality hS' hS m
    change hS'.extClass.comp (Ext.mk₀ (𝟙 M)) rfl =
      (Ext.mk₀ a).comp hS.extClass rfl at h
    rw [Ext.comp_mk₀_id] at h
    exact h
  exact ⟨E, l, r, hzero, hS', hCompat.trans (by rw [ha, hz])⟩

/-- A short exact sequence with a section of its projection represents the
zero class in first Ext. -/
theorem extOne_shortExact_eq_zero_of_section {S : ShortComplex C} (hS : S.ShortExact)
    (s : S.X₃ ⟶ S.X₂) (hs : s ≫ S.g = 𝟙 S.X₃) : hS.extClass = 0 := by
  rw [← Ext.mk₀_id_comp hS.extClass, ← hs, ← Ext.mk₀_comp_mk₀,
    Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]

end Uniruledness.AbelianCover
