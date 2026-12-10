import Uniruledness.AbelianCover.CechResidueConnecting

/-!
# Comparing first Čech cohomology when residue cohomology vanishes
-/

namespace Uniruledness.AbelianCover

section

variable {R A₀ A₁ A₂ B₀ B₁ B₂ : Type*} [CommRing R]
variable [AddCommGroup A₀] [Module R A₀] [AddCommGroup A₁] [Module R A₁]
variable [AddCommGroup A₂] [Module R A₂] [AddCommGroup B₀] [Module R B₀]
variable [AddCommGroup B₁] [Module R B₁] [AddCommGroup B₂] [Module R B₂]
variable (d₀ : A₀ →ₗ[R] A₁) (d₁ : A₁ →ₗ[R] A₂) (e₀ : B₀ →ₗ[R] B₁) (e₁ : B₁ →ₗ[R] B₂)
variable (r₀ : A₀ →ₗ[R] B₀) (r₁ : A₁ →ₗ[R] B₁) (r₂ : A₂ →ₗ[R] B₂)

/-- Encode a coboundary as a point of the first cocycle module. -/
def cechOneBoundaries (hComp : ∀ x, d₁ (d₀ x) = 0) : A₀ →ₗ[R] d₁.ker :=
  d₀.codRestrict d₁.ker hComp

/-- If residue is surjective on zero-cochains and its cohomology in
degrees zero and one vanishes, including the kernel complex induces an
isomorphism in degree one. -/
noncomputable def cechResidueKernelHOneEquiv
    (hComp : ∀ x, d₁ (d₀ x) = 0) (hCom₀ : ∀ x, r₁ (d₀ x) = e₀ (r₀ x))
    (hCom₁ : ∀ x, r₂ (d₁ x) = e₁ (r₁ x)) (hSurj : Function.Surjective r₀)
    (hZero : Function.Injective e₀) (hExact : Function.Exact e₀ e₁) :
    (↥(cechResidueKernelCycles d₁ r₁) ⧸ (cechResidueKernelBoundary d₀ d₁ e₀ r₀ r₁ hCom₀ hComp).range)
      ≃ₗ[R] (↥d₁.ker ⧸ (cechOneBoundaries d₀ d₁ hComp).range) := by
  let P := cechResidueKernelCycles d₁ r₁
  let p₀ := cechResidueKernelBoundary d₀ d₁ e₀ r₀ r₁ hCom₀ hComp
  let q₀ := cechOneBoundaries d₀ d₁ hComp
  let p := p₀.range
  let q := q₀.range
  let ι : P →ₗ[R] d₁.ker := P.subtype.codRestrict d₁.ker fun x => x.property.1
  have hMap : p ≤ q.comap ι := by
    rintro _ ⟨a, rfl⟩
    exact ⟨a.val, rfl⟩
  let F := p.mapQ q ι hMap
  refine LinearEquiv.ofBijective F ⟨?_, ?_⟩
  · apply (injective_iff_map_eq_zero F).mpr
    intro z hz
    obtain ⟨a, rfl⟩ := p.mkQ_surjective z
    have ha : q.mkQ (ι a) = 0 := hz
    have ha' : ι a ∈ q := (Submodule.Quotient.mk_eq_zero q).mp ha
    obtain ⟨x, hx⟩ := ha'
    have hdx : d₀ x = a.val := congrArg Subtype.val hx
    have hrx : r₀ x = 0 := by
      apply hZero
      rw [← hCom₀, hdx, map_zero]
      exact a.property.2
    exact (Submodule.Quotient.mk_eq_zero p).mpr ⟨⟨x, hrx⟩, Subtype.ext hdx⟩
  · intro z
    obtain ⟨a, rfl⟩ := q.mkQ_surjective z
    have hCycle : e₁ (r₁ a.val) = 0 := by
      rw [← hCom₁, LinearMap.mem_ker.mp a.property, map_zero]
    obtain ⟨b, hb⟩ := (hExact (r₁ a.val)).mp hCycle
    obtain ⟨x, hx⟩ := hSurj b
    let y : P := ⟨a.val - d₀ x, by
      constructor
      · change d₁ (a.val - d₀ x) = 0
        rw [map_sub, LinearMap.mem_ker.mp a.property, hComp, sub_self]
      · change r₁ (a.val - d₀ x) = 0
        rw [map_sub, hCom₀, hx, hb, sub_self]⟩
    refine ⟨p.mkQ y, ?_⟩
    change q.mkQ (a - q₀ x) = q.mkQ a
    have hq : q.mkQ (q₀ x) = 0 := (Submodule.Quotient.mk_eq_zero q).mpr ⟨x, rfl⟩
    rw [map_sub, hq, sub_zero]

end

end Uniruledness.AbelianCover
