import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.Exact.Basic

/-!
# Connecting from residue sections to the first cohomology of a kernel complex
-/

namespace Uniruledness.AbelianCover

section

variable {R A₀ A₁ A₂ B₀ B₁ : Type*} [CommRing R]
variable [AddCommGroup A₀] [Module R A₀] [AddCommGroup A₁] [Module R A₁]
variable [AddCommGroup A₂] [Module R A₂] [AddCommGroup B₀] [Module R B₀]
variable [AddCommGroup B₁] [Module R B₁]
variable (d₀ : A₀ →ₗ[R] A₁) (d₁ : A₁ →ₗ[R] A₂) (e₀ : B₀ →ₗ[R] B₁)
variable (r₀ : A₀ →ₗ[R] B₀) (r₁ : A₁ →ₗ[R] B₁)

/-- The first cocycles of the kernel complex. -/
abbrev cechResidueKernelCycles : Submodule R A₁ := d₁.ker ⊓ r₁.ker

/-- The degree-zero residue map on cocycles. -/
def cechResidueOnCycles (hCom : ∀ x, r₁ (d₀ x) = e₀ (r₀ x)) : d₀.ker →ₗ[R] e₀.ker :=
  (r₀.domRestrict d₀.ker).codRestrict e₀.ker (fun x => by
    change e₀ (r₀ x) = 0
    rw [← hCom, LinearMap.mem_ker.mp x.property, map_zero])

/-- Coboundaries formed using degree-zero cochains in the kernel of residue. -/
def cechResidueKernelBoundary (hCom : ∀ x, r₁ (d₀ x) = e₀ (r₀ x))
    (hComp : ∀ x, d₁ (d₀ x) = 0) : r₀.ker →ₗ[R] cechResidueKernelCycles d₁ r₁ :=
  (d₀.domRestrict r₀.ker).codRestrict (cechResidueKernelCycles d₁ r₁) (fun x => by
    change d₁ (d₀ x) = 0 ∧ r₁ (d₀ x) = 0
    exact ⟨hComp x, by rw [hCom, LinearMap.mem_ker.mp x.property, map_zero]⟩)

/-- If degree one of the middle complex is exact, a residue cocycle lifts
to a kernel cocycle by taking the differential of any degree-zero lift.
The two indicated quotients remove precisely the ambiguity of the lift. -/
noncomputable def cechResidueConnectingEquiv (hCom : ∀ x, r₁ (d₀ x) = e₀ (r₀ x))
    (hExact : Function.Exact d₀ d₁) (hRes : Function.Surjective r₀) :
    (↥e₀.ker ⧸ (cechResidueOnCycles d₀ e₀ r₀ r₁ hCom).range) ≃ₗ[R]
      (↥(cechResidueKernelCycles d₁ r₁) ⧸
        (cechResidueKernelBoundary d₀ d₁ e₀ r₀ r₁ hCom
          (fun x => (hExact (d₀ x)).mpr ⟨x, rfl⟩)).range) := by
  let hComp (x : A₀) : d₁ (d₀ x) = 0 := (hExact (d₀ x)).mpr ⟨x, rfl⟩
  let T := (r₁.comp d₀).ker
  let f₀ : T →ₗ[R] e₀.ker := (r₀.domRestrict T).codRestrict e₀.ker (fun x => by
    change e₀ (r₀ x) = 0
    rw [← hCom]
    exact LinearMap.mem_ker.mp x.property)
  let g₀ : T →ₗ[R] cechResidueKernelCycles d₁ r₁ :=
    (d₀.domRestrict T).codRestrict (cechResidueKernelCycles d₁ r₁) (fun x =>
      ⟨hComp x, LinearMap.mem_ker.mp x.property⟩)
  let fCycles := cechResidueOnCycles d₀ e₀ r₀ r₁ hCom
  let gBoundaries := cechResidueKernelBoundary d₀ d₁ e₀ r₀ r₁ hCom hComp
  let f := fCycles.range.mkQ.comp f₀
  let g := gBoundaries.range.mkQ.comp g₀
  have hf₀ : Function.Surjective f₀ := by
    intro b
    obtain ⟨x, hx⟩ := hRes (b : B₀)
    have hx' : x ∈ T := by
      change r₁ (d₀ x) = 0
      rw [hCom, hx, LinearMap.mem_ker.mp b.property]
    exact ⟨⟨x, hx'⟩, Subtype.ext hx⟩
  have hg₀ : Function.Surjective g₀ := by
    intro a
    obtain ⟨x, hx⟩ := (hExact a).mp a.property.1
    have hx' : x ∈ T := by
      change r₁ (d₀ x) = 0
      rw [hx]
      exact a.property.2
    exact ⟨⟨x, hx'⟩, Subtype.ext hx⟩
  have hKer : f.ker = g.ker := by
    ext x
    change f₀ x ∈ fCycles.range.mkQ.ker ↔ g₀ x ∈ gBoundaries.range.mkQ.ker
    rw [Submodule.ker_mkQ, Submodule.ker_mkQ, LinearMap.mem_range, LinearMap.mem_range]
    constructor
    · rintro ⟨y, hy⟩
      have hyR : r₀ y = r₀ x := congrArg Subtype.val hy
      have hz : (x : A₀) - y ∈ r₀.ker := by
        change r₀ ((x : A₀) - y) = 0
        rw [map_sub, hyR, sub_self]
      refine ⟨⟨(x : A₀) - y, hz⟩, Subtype.ext ?_⟩
      change d₀ ((x : A₀) - y) = d₀ x
      rw [map_sub, LinearMap.mem_ker.mp y.property, sub_zero]
    · rintro ⟨z, hz⟩
      have hzD : d₀ z = d₀ x := congrArg Subtype.val hz
      have hy : (x : A₀) - z ∈ d₀.ker := by
        change d₀ ((x : A₀) - z) = 0
        rw [map_sub, hzD, sub_self]
      refine ⟨⟨(x : A₀) - z, hy⟩, Subtype.ext ?_⟩
      change r₀ ((x : A₀) - z) = r₀ x
      rw [map_sub, LinearMap.mem_ker.mp z.property, sub_zero]
  exact (f.quotKerEquivOfSurjective (fCycles.range.mkQ_surjective.comp hf₀)).symm ≪≫ₗ
    Submodule.quotEquivOfEq f.ker g.ker hKer ≪≫ₗ
    g.quotKerEquivOfSurjective (gBoundaries.range.mkQ_surjective.comp hg₀)

end

end Uniruledness.AbelianCover
