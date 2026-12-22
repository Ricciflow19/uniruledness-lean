import Uniruledness.AbelianCover.CechResidueConnecting

/-!
# The connecting map on an explicit logarithmic lift
-/

namespace Uniruledness.AbelianCover

section

variable {R A₀ A₁ A₂ B₀ B₁ : Type*} [CommRing R]
variable [AddCommGroup A₀] [Module R A₀] [AddCommGroup A₁] [Module R A₁]
variable [AddCommGroup A₂] [Module R A₂] [AddCommGroup B₀] [Module R B₀]
variable [AddCommGroup B₁] [Module R B₁]
variable (d₀ : A₀ →ₗ[R] A₁) (d₁ : A₁ →ₗ[R] A₂) (e₀ : B₀ →ₗ[R] B₁)
variable (r₀ : A₀ →ₗ[R] B₀) (r₁ : A₁ →ₗ[R] B₁)

set_option maxHeartbeats 3900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The connecting isomorphism sends the residue of a logarithmic lift
to the class of its coboundary. -/
theorem cechResidueConnectingEquiv_apply_lift (hCom : ∀ x, r₁ (d₀ x) = e₀ (r₀ x))
    (hExact : Function.Exact d₀ d₁) (hRes : Function.Surjective r₀)
    (x : A₀) (hx : r₁ (d₀ x) = 0) :
    cechResidueConnectingEquiv d₀ d₁ e₀ r₀ r₁ hCom hExact hRes
        (Submodule.Quotient.mk ⟨r₀ x, LinearMap.mem_ker.mpr ((hCom x).symm.trans hx)⟩) =
      Submodule.Quotient.mk
        ⟨d₀ x, (hExact (d₀ x)).mpr ⟨x, rfl⟩, LinearMap.mem_ker.mpr hx⟩ := by
  let z : (r₁.comp d₀).ker := ⟨x, LinearMap.mem_ker.mpr hx⟩
  simp only [cechResidueConnectingEquiv, LinearEquiv.trans_apply]
  rw [show (⟨r₀ x, LinearMap.mem_ker.mpr ((hCom x).symm.trans hx)⟩ : e₀.ker) =
    (r₀.domRestrict (r₁.comp d₀).ker).codRestrict e₀.ker (fun y => by
      change e₀ (r₀ y) = 0
      rw [← hCom]
      exact LinearMap.mem_ker.mp y.property) z from rfl]
  simp only [← Submodule.mkQ_apply]
  rw [← LinearMap.comp_apply]
  simp only [LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

end

end Uniruledness.AbelianCover
