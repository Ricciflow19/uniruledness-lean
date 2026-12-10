import Uniruledness.AbelianCover.TopExteriorPowerDeterminant

/-!
# Rank-one coordinates in a top exterior power
-/

namespace Uniruledness.AbelianCover

open Module

noncomputable section

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The wedge of a basis trivializes the top exterior power over
the coefficient ring. -/
def topExteriorPowerEquiv {n : ℕ} (b : Basis (Fin n) R M) : R ≃ₗ[R] ⋀[R]^n M := by
  let w := exteriorPower.ιMulti R n b
  let d : ⋀[R]^n M →ₗ[R] R := exteriorPower.alternatingMapLinearEquiv b.det
  let l : R →ₗ[R] ⋀[R]^n M :=
    { toFun := fun a => a • w
      map_add' := fun a z => add_smul a z w
      map_smul' := fun a z => mul_smul a z w }
  have hValue : d w = 1 :=
    (exteriorPower.alternatingMapLinearEquiv_apply_ιMulti b.det b).trans b.det_self
  have hLeft : Function.LeftInverse d l := by
    intro a
    change d (a • w) = a
    rw [map_smul, hValue, smul_eq_mul, mul_one]
  have hRange : l.range = ⊤ := by
    apply top_unique
    rw [← exteriorPower.ιMulti_span R n M]
    apply Submodule.span_le.mpr
    rintro _ ⟨v, rfl⟩
    let p := b.constr R v
    have hp : p ∘ b = v := funext fun i => b.constr_basis R v i
    have hv := topExteriorPower_map_basis b b p
    rw [exteriorPower.map_apply_ιMulti, hp] at hv
    exact ⟨(LinearMap.toMatrix b b p).det, hv.symm⟩
  exact LinearEquiv.ofBijective l ⟨hLeft.injective, LinearMap.range_eq_top.mp hRange⟩

theorem topExteriorPowerEquiv_apply_one {n : ℕ} (b : Basis (Fin n) R M) :
    topExteriorPowerEquiv b 1 = exteriorPower.ιMulti R n b := by
  change (1 : R) • exteriorPower.ιMulti R n b = _
  exact one_smul R _

end

end Uniruledness.AbelianCover
