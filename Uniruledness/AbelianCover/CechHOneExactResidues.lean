import Uniruledness.AbelianCover.CechHOneProduct

/-!
# First Čech cohomology of the regular and logarithmic complexes
-/

namespace Uniruledness.AbelianCover

noncomputable section

variable {R A₀ A₁ A₂ B₀ B₁ B₂ C₀ C₁ C₂ : Type*} [CommRing R]
variable [AddCommGroup A₀] [Module R A₀] [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂]
variable [AddCommGroup B₀] [Module R B₀] [AddCommGroup B₁] [Module R B₁] [AddCommGroup B₂] [Module R B₂]
variable [AddCommGroup C₀] [Module R C₀] [AddCommGroup C₁] [Module R C₁] [AddCommGroup C₂] [Module R C₂]

set_option maxHeartbeats 6200000 in
set_option backward.isDefEq.respectTransparency false in
/-- An injective regular-to-logarithmic cochain map induces an isomorphism
on first cohomology when its residue cokernel is acyclic in degrees zero and one. -/
def cechHOneEquivOfExactResidues
    (d₀ : A₀ →ₗ[R] A₁) (d₁ : A₁ →ₗ[R] A₂)
    (e₀ : B₀ →ₗ[R] B₁) (e₁ : B₁ →ₗ[R] B₂)
    (s₀ : C₀ →ₗ[R] C₁) (s₁ : C₁ →ₗ[R] C₂)
    (f₀ : A₀ →ₗ[R] B₀) (f₁ : A₁ →ₗ[R] B₁) (f₂ : A₂ →ₗ[R] B₂)
    (r₀ : B₀ →ₗ[R] C₀) (r₁ : B₁ →ₗ[R] C₁) (r₂ : B₂ →ₗ[R] C₂)
    (hd : ∀ x, d₁ (d₀ x) = 0) (he : ∀ x, e₁ (e₀ x) = 0)
    (hf₀ : ∀ x, f₁ (d₀ x) = e₀ (f₀ x)) (hf₁ : ∀ x, f₂ (d₁ x) = e₁ (f₁ x))
    (hr₀ : ∀ x, r₁ (e₀ x) = s₀ (r₀ x)) (hr₁ : ∀ x, r₂ (e₁ x) = s₁ (r₁ x))
    (hInj₁ : Function.Injective f₁) (hInj₂ : Function.Injective f₂)
    (hExact₀ : Function.Exact f₀ r₀) (hExact₁ : Function.Exact f₁ r₁)
    (hSurj : Function.Surjective r₀) (hZero : Function.Injective s₀) (hOne : Function.Exact s₀ s₁) :
    CechHOne d₀ d₁ hd ≃ₗ[R] CechHOne e₀ e₁ he := by
  let P := d₁.ker
  let Q := cechResidueKernelCycles e₁ r₁
  let F : P →ₗ[R] Q := (f₁.domRestrict P).codRestrict Q (fun x => by
    constructor
    · change e₁ (f₁ x.val) = 0
      rw [← hf₁, LinearMap.mem_ker.mp x.property, map_zero]
    · exact (hExact₁ _).mpr ⟨x.val, rfl⟩)
  have hInjective : Function.Injective F := by
    intro x y h
    exact Subtype.ext (hInj₁ (congrArg Subtype.val h))
  have hSurjective : Function.Surjective F := by
    intro y
    obtain ⟨x, hx⟩ := (hExact₁ y.val).mp y.property.2
    have hClosed : x ∈ P := by
      change d₁ x = 0
      apply hInj₂
      rw [hf₁, hx, map_zero]
      exact y.property.1
    exact ⟨⟨x, hClosed⟩, Subtype.ext hx⟩

  let E : P ≃ₗ[R] Q := LinearEquiv.ofBijective F ⟨hInjective, hSurjective⟩
  let p₀ := cechOneBoundaries d₀ d₁ hd
  let q₀ := cechResidueKernelBoundary e₀ e₁ s₀ r₀ r₁ hr₀ he
  have hBoundaries : p₀.range.map E.toLinearMap = q₀.range := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      let u : r₀.ker := ⟨f₀ x, (hExact₀ _).mpr ⟨x, rfl⟩⟩
      exact ⟨u, Subtype.ext (hf₀ x).symm⟩
    · rintro ⟨u, rfl⟩
      obtain ⟨x, hx⟩ := (hExact₀ u.val).mp (LinearMap.mem_ker.mp u.property)
      refine ⟨p₀ x, ⟨x, rfl⟩, Subtype.ext ?_⟩
      change f₁ (d₀ x) = e₀ u.val
      rw [hf₀, hx]
  exact (Submodule.Quotient.equiv p₀.range q₀.range E hBoundaries).trans
    (cechResidueKernelHOneEquiv e₀ e₁ s₀ s₁ r₀ r₁ r₂ he hr₀ hr₁ hSurj hZero hOne)

end

end Uniruledness.AbelianCover
