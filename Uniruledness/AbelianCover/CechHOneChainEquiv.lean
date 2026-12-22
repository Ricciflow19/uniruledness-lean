import Uniruledness.AbelianCover.CechHOneProduct

/-!
# Transport of first Čech cohomology along cochain isomorphisms
-/

namespace Uniruledness.AbelianCover

noncomputable section

variable {R A₀ A₁ A₂ B₀ B₁ B₂ : Type*} [CommRing R]
variable [AddCommGroup A₀] [Module R A₀] [AddCommGroup A₁] [Module R A₁]
variable [AddCommGroup A₂] [Module R A₂] [AddCommGroup B₀] [Module R B₀]
variable [AddCommGroup B₁] [Module R B₁] [AddCommGroup B₂] [Module R B₂]

/-- An isomorphism of two successive cochain modules identifies the
kernels of the differential when the square commutes. -/
def cechKernelEquivOfChain (d : A₀ →ₗ[R] A₁) (e : B₀ →ₗ[R] B₁)
    (F : A₀ ≃ₗ[R] B₀) (G : A₁ ≃ₗ[R] B₁) (h : ∀ x, G (d x) = e (F x)) :
    d.ker ≃ₗ[R] e.ker where
  toFun x := ⟨F x.val, by
    change e (F x.val) = 0
    rw [← h, LinearMap.mem_ker.mp x.property, map_zero]⟩
  invFun y := ⟨F.symm y.val, by
    change d (F.symm y.val) = 0
    apply G.injective
    rw [h, LinearEquiv.apply_symm_apply, LinearMap.mem_ker.mp y.property, map_zero]⟩
  left_inv x := Subtype.ext (F.symm_apply_apply x.val)
  right_inv y := Subtype.ext (F.apply_symm_apply y.val)
  map_add' x y := Subtype.ext (F.map_add x.val y.val)
  map_smul' t x := Subtype.ext (F.map_smul t x.val)

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
/-- An isomorphism of the first three cochain modules which commutes with
both differentials induces an isomorphism on first cohomology. -/
def cechHOneEquivOfChain
    (d₀ : A₀ →ₗ[R] A₁) (d₁ : A₁ →ₗ[R] A₂) (e₀ : B₀ →ₗ[R] B₁) (e₁ : B₁ →ₗ[R] B₂)
    (hd : ∀ x, d₁ (d₀ x) = 0) (he : ∀ x, e₁ (e₀ x) = 0)
    (F₀ : A₀ ≃ₗ[R] B₀) (F₁ : A₁ ≃ₗ[R] B₁) (F₂ : A₂ ≃ₗ[R] B₂)
    (h₀ : ∀ x, F₁ (d₀ x) = e₀ (F₀ x)) (h₁ : ∀ x, F₂ (d₁ x) = e₁ (F₁ x)) :
    CechHOne d₀ d₁ hd ≃ₗ[R] CechHOne e₀ e₁ he := by
  let P := d₁.ker
  let Q := e₁.ker
  let E : P ≃ₗ[R] Q := cechKernelEquivOfChain d₁ e₁ F₁ F₂ h₁
  let p := (cechOneBoundaries d₀ d₁ hd).range
  let q := (cechOneBoundaries e₀ e₁ he).range
  have hBoundaries : p.map E.toLinearMap = q := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨F₀ x, Subtype.ext (h₀ x).symm⟩
    · rintro ⟨y, rfl⟩
      refine ⟨_, ⟨F₀.symm y, rfl⟩, Subtype.ext ?_⟩
      change F₁ (d₀ (F₀.symm y)) = e₀ y
      rw [h₀, LinearEquiv.apply_symm_apply]
  exact Submodule.Quotient.equiv p q E hBoundaries

end

end Uniruledness.AbelianCover
