import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-!
# Descent of normality from principal neighborhoods
-/

namespace Uniruledness.AbelianCover

private theorem powers_le_nonZeroDivisors {R : Type*} [CommRing R] [IsDomain R]
    {f : R} (hf : f ≠ 0) : Submonoid.powers f ≤ nonZeroDivisors R := by
  rintro _ ⟨n, rfl⟩
  exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero n hf)

/-- If each maximal ideal lies in a normal principal open, the affine
domain itself is integrally closed. -/
theorem affine_isIntegrallyClosed_of_away (A : Type*) [CommRing A] [IsDomain A]
    (hCover : ∀ M : Ideal A, M.IsMaximal →
      ∃ f : A, f ∉ M ∧ IsIntegrallyClosed (Localization.Away f)) : IsIntegrallyClosed A := by
  classical
  let F := FractionRing A
  apply (isIntegrallyClosed_iff F).mpr
  intro z hz
  let I : Ideal A :=
    { carrier := {d | ∃ a : A, algebraMap A F a = z * algebraMap A F d}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro x y ⟨a, ha⟩ ⟨b, hb⟩
        exact ⟨a + b, by rw [map_add, ha, hb, map_add, mul_add]⟩
      smul_mem' := by
        rintro r x ⟨a, ha⟩
        refine ⟨r * a, ?_⟩
        rw [smul_eq_mul, map_mul, ha, map_mul]
        ac_rfl }
  have hI : I = ⊤ := by
    by_contra hI
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal I hI
    obtain ⟨f, hf, hNormal⟩ := hCover M hM
    have hf₀ : f ≠ 0 := by
      intro h
      exact hf (by simpa [h] using M.zero_mem)
    let B := Localization.Away f
    let hUnit : IsUnit (algebraMap A F f) :=
      isUnit_iff_ne_zero.mpr (by simpa using (IsFractionRing.injective A F).ne hf₀)
    let g : B →+* F := IsLocalization.Away.lift f hUnit
    letI : Algebra B F := g.toAlgebra
    have hg : g.comp (algebraMap A B) = algebraMap A F :=
      IsLocalization.Away.lift_comp f hUnit
    have hg_apply (a : A) : g (algebraMap A B a) = algebraMap A F a :=
      DFunLike.congr_fun hg a
    letI : IsScalarTower A B F := IsScalarTower.of_algebraMap_eq fun a =>
      (hg_apply a).symm
    letI : IsFractionRing B F := IsLocalization.isFractionRing_of_isLocalization
      B F (powers_le_nonZeroDivisors hf₀)
    obtain ⟨b, hb⟩ := (isIntegrallyClosed_iff F).mp hNormal (hz.tower_top (A := B))
    let e := IsLocalization.Away.sec f b
    have he : b * algebraMap A B (f ^ e.2) = algebraMap A B e.1 :=
      IsLocalization.Away.sec_spec f b
    have he' : z * algebraMap A F (f ^ e.2) = algebraMap A F e.1 := by
      have h := congrArg g he
      rw [map_mul] at h
      change algebraMap B F b * g (algebraMap A B (f ^ e.2)) = g (algebraMap A B e.1) at h
      rw [hb, hg_apply, hg_apply] at h
      exact h
    have hd : f ^ e.2 ∈ I := ⟨e.1, he'.symm⟩
    letI : M.IsMaximal := hM
    exact hf (Ideal.IsPrime.mem_of_pow_mem inferInstance _ (hle hd))
  have hOne : 1 ∈ I := by
    simpa only [hI] using (Ideal.mem_top : (1 : A) ∈ (⊤ : Ideal A))
  obtain ⟨a, ha⟩ := hOne
  exact ⟨a, by simpa using ha⟩

end Uniruledness.AbelianCover
