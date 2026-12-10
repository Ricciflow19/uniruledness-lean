import Uniruledness.AbelianCover.CechHOneProduct

/-!
# First Čech cohomology from an acyclic middle complex
-/

namespace Uniruledness.AbelianCover

noncomputable section

variable {R A₀ A₁ A₂ B₀ B₁ B₂ C₀ C₁ : Type*} [CommRing R]
variable [AddCommGroup A₀] [Module R A₀] [AddCommGroup A₁] [Module R A₁]
variable [AddCommGroup A₂] [Module R A₂] [AddCommGroup B₀] [Module R B₀]
variable [AddCommGroup B₁] [Module R B₁] [AddCommGroup B₂] [Module R B₂]
variable [AddCommGroup C₀] [Module R C₀] [AddCommGroup C₁] [Module R C₁]

/-- The map on zero-cocycles obtained by restricting a degree-zero
cochain map to the kernels of the respective differentials. -/
def cechZeroCyclesMap (e₀ : B₀ →ₗ[R] B₁) (s₀ : C₀ →ₗ[R] C₁)
    (r₀ : B₀ →ₗ[R] C₀) (r₁ : B₁ →ₗ[R] C₁)
    (hr : ∀ x, r₁ (e₀ x) = s₀ (r₀ x)) : e₀.ker →ₗ[R] s₀.ker :=
  (r₀.domRestrict e₀.ker).codRestrict s₀.ker (fun x => by
    change s₀ (r₀ x.val) = 0
    rw [← hr, LinearMap.mem_ker.mp x.property, map_zero])

set_option maxHeartbeats 7700000 in
set_option backward.isDefEq.respectTransparency false in
private def cechHOneEquivOfAcyclicMiddleWithLift
    (d₀ : A₀ →ₗ[R] A₁) (d₁ : A₁ →ₗ[R] A₂) (e₀ : B₀ →ₗ[R] B₁) (e₁ : B₁ →ₗ[R] B₂)
    (s₀ : C₀ →ₗ[R] C₁) (f₀ : A₀ →ₗ[R] B₀) (f₁ : A₁ →ₗ[R] B₁) (f₂ : A₂ →ₗ[R] B₂)
    (r₀ : B₀ →ₗ[R] C₀) (r₁ : B₁ →ₗ[R] C₁)
    (hd : ∀ x, d₁ (d₀ x) = 0)
    (hf₀ : ∀ x, f₁ (d₀ x) = e₀ (f₀ x)) (hf₁ : ∀ x, f₂ (d₁ x) = e₁ (f₁ x))
    (hr₀ : ∀ x, r₁ (e₀ x) = s₀ (r₀ x))
    (hi₁ : Function.Injective f₁) (hi₂ : Function.Injective f₂)
    (hx₀ : Function.Exact f₀ r₀) (hx₁ : Function.Exact f₁ r₁)
    (hSurj : Function.Surjective r₀) (hMiddle : Function.Exact e₀ e₁) :
    {E : (↥s₀.ker ⧸ (cechZeroCyclesMap e₀ s₀ r₀ r₁ hr₀).range) ≃ₗ[R] CechHOne d₀ d₁ hd //
    ∀ (z : s₀.ker) (y : B₀) (v : d₁.ker),
      r₀ y = z.val → f₁ v.val = e₀ y →
      E ((cechZeroCyclesMap e₀ s₀ r₀ r₁ hr₀).range.mkQ z) =
        (cechOneBoundaries d₀ d₁ hd).range.mkQ v} := by
  let boundary := cechOneBoundaries d₀ d₁ hd
  let p := boundary.range
  let J := cechZeroCyclesMap e₀ s₀ r₀ r₁ hr₀
  have lift (z : s₀.ker) : ∃ (x : B₀) (u : d₁.ker), r₀ x = z.val ∧ f₁ u.val = e₀ x := by
    obtain ⟨x, hx⟩ := hSurj z.val
    have hClosed : r₁ (e₀ x) = 0 := by rw [hr₀, hx, LinearMap.mem_ker.mp z.property]
    obtain ⟨w, hw⟩ := (hx₁ (e₀ x)).mp hClosed
    have hW : d₁ w = 0 := by
      apply hi₂
      rw [hf₁, hw, map_zero]
      exact (hMiddle _).mpr ⟨x, rfl⟩
    exact ⟨x, ⟨w, hW⟩, hx, hw⟩
  choose x u hx using lift
  have hChoice (z : s₀.ker) (y : B₀) (v : d₁.ker)
      (hy : r₀ y = z.val) (hv : f₁ v.val = e₀ y) : p.mkQ (u z) = p.mkQ v := by
    have hZero : r₀ (x z - y) = 0 := by rw [map_sub, (hx z).1, hy, sub_self]
    obtain ⟨w, hw⟩ := (hx₀ (x z - y)).mp hZero
    have hDiff : (u z).val - v.val = d₀ w := by
      apply hi₁
      rw [map_sub, (hx z).2, hv, hf₀, hw, map_sub]
    have hBoundary : u z - v ∈ p := ⟨w, Subtype.ext hDiff.symm⟩
    exact sub_eq_zero.mp (by
      rw [← map_sub]
      exact (Submodule.Quotient.mk_eq_zero p).mpr hBoundary)
  let δ : s₀.ker →ₗ[R] CechHOne d₀ d₁ hd :=
    { toFun := fun z => p.mkQ (u z)
      map_add' := fun z w => by
        have h := hChoice (z + w) (x z + x w) (u z + u w)
          (by
            change r₀ (x z + x w) = z.val + w.val
            rw [map_add, (hx z).1, (hx w).1])
          (by
            change f₁ ((u z).val + (u w).val) = e₀ (x z + x w)
            rw [map_add, map_add, (hx z).2, (hx w).2])
        exact h.trans (p.mkQ.map_add _ _)
      map_smul' := fun c z => by
        have h := hChoice (c • z) (c • x z) (c • u z)
          (by
            change r₀ (c • x z) = c • z.val
            rw [map_smul, (hx z).1])
          (by
            change f₁ (c • (u z).val) = e₀ (c • x z)
            rw [map_smul, map_smul, (hx z).2])
        exact h.trans (p.mkQ.map_smul _ _) }
  have hRange : J.range ≤ δ.ker := by
    rintro _ ⟨y, rfl⟩
    change p.mkQ (u (J y)) = 0
    have h : f₁ (0 : d₁.ker).val = e₀ y.val := by
      change f₁ 0 = e₀ y.val
      rw [map_zero, LinearMap.mem_ker.mp y.property]
    rw [hChoice (J y) y.val 0 rfl h, map_zero]
  have hKernel (z : s₀.ker) (hz : δ z = 0) : z ∈ J.range := by
    obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero p).mp hz
    have hW : d₀ w = (u z).val := congrArg Subtype.val hw
    let b := x z - f₀ w
    have hb : e₀ b = 0 := by rw [map_sub, ← hf₀, hW, (hx z).2, sub_self]
    refine ⟨⟨b, hb⟩, Subtype.ext ?_⟩
    change r₀ b = z.val
    have hw₀ : r₀ (f₀ w) = 0 := (hx₀ _).mpr ⟨w, rfl⟩
    rw [show b = x z - f₀ w from rfl, map_sub, (hx z).1, hw₀, sub_zero]
  let Δ := J.range.liftQ δ hRange
  refine ⟨LinearEquiv.ofBijective Δ ⟨?_, ?_⟩, ?_⟩
  · apply (injective_iff_map_eq_zero Δ).mpr
    intro x hx
    obtain ⟨z, rfl⟩ := J.range.mkQ_surjective x
    exact (Submodule.Quotient.mk_eq_zero J.range).mpr (hKernel z hx)
  · intro y
    obtain ⟨v, rfl⟩ := p.mkQ_surjective y
    have hv : e₁ (f₁ v.val) = 0 := by
      rw [← hf₁, LinearMap.mem_ker.mp v.property, map_zero]
    obtain ⟨b, hb⟩ := (hMiddle _).mp hv
    have hz : s₀ (r₀ b) = 0 := by
      rw [← hr₀, hb]
      exact (hx₁ _).mpr ⟨v.val, rfl⟩
    let z : s₀.ker := ⟨r₀ b, hz⟩
    exact ⟨J.range.mkQ z, hChoice z b v rfl hb.symm⟩
  · intro z y v hy hv
    change p.mkQ (u z) = p.mkQ v
    exact hChoice z y v hy hv

set_option maxHeartbeats 7200000 in
set_option backward.isDefEq.respectTransparency false in
/-- If the middle complex is exact at degree one, differences of local
lifts identify the first cohomology of the kernel with the quotient of
zero-cocycles of the right complex by those coming from the middle. -/
def cechHOneEquivOfAcyclicMiddle
    (d₀ : A₀ →ₗ[R] A₁) (d₁ : A₁ →ₗ[R] A₂) (e₀ : B₀ →ₗ[R] B₁) (e₁ : B₁ →ₗ[R] B₂)
    (s₀ : C₀ →ₗ[R] C₁) (f₀ : A₀ →ₗ[R] B₀) (f₁ : A₁ →ₗ[R] B₁) (f₂ : A₂ →ₗ[R] B₂)
    (r₀ : B₀ →ₗ[R] C₀) (r₁ : B₁ →ₗ[R] C₁)
    (hd : ∀ x, d₁ (d₀ x) = 0)
    (hf₀ : ∀ x, f₁ (d₀ x) = e₀ (f₀ x)) (hf₁ : ∀ x, f₂ (d₁ x) = e₁ (f₁ x))
    (hr₀ : ∀ x, r₁ (e₀ x) = s₀ (r₀ x))
    (hi₁ : Function.Injective f₁) (hi₂ : Function.Injective f₂)
    (hx₀ : Function.Exact f₀ r₀) (hx₁ : Function.Exact f₁ r₁)
    (hSurj : Function.Surjective r₀) (hMiddle : Function.Exact e₀ e₁) :
    (↥s₀.ker ⧸ (cechZeroCyclesMap e₀ s₀ r₀ r₁ hr₀).range) ≃ₗ[R] CechHOne d₀ d₁ hd :=
  (cechHOneEquivOfAcyclicMiddleWithLift d₀ d₁ e₀ e₁ s₀ f₀ f₁ f₂ r₀ r₁ hd hf₀ hf₁ hr₀ hi₁ hi₂ hx₀ hx₁ hSurj hMiddle).val

/-- The connecting class is represented by any lift of the given
zero-cocycle and the resulting differential in the kernel. -/
theorem cechHOneEquivOfAcyclicMiddle_apply_lift
    (d₀ : A₀ →ₗ[R] A₁) (d₁ : A₁ →ₗ[R] A₂) (e₀ : B₀ →ₗ[R] B₁) (e₁ : B₁ →ₗ[R] B₂)
    (s₀ : C₀ →ₗ[R] C₁) (f₀ : A₀ →ₗ[R] B₀) (f₁ : A₁ →ₗ[R] B₁) (f₂ : A₂ →ₗ[R] B₂)
    (r₀ : B₀ →ₗ[R] C₀) (r₁ : B₁ →ₗ[R] C₁)
    (hd : ∀ x, d₁ (d₀ x) = 0)
    (hf₀ : ∀ x, f₁ (d₀ x) = e₀ (f₀ x)) (hf₁ : ∀ x, f₂ (d₁ x) = e₁ (f₁ x))
    (hr₀ : ∀ x, r₁ (e₀ x) = s₀ (r₀ x))
    (hi₁ : Function.Injective f₁) (hi₂ : Function.Injective f₂)
    (hx₀ : Function.Exact f₀ r₀) (hx₁ : Function.Exact f₁ r₁)
    (hSurj : Function.Surjective r₀) (hMiddle : Function.Exact e₀ e₁) :
    (z : s₀.ker) (y : B₀) (v : d₁.ker) (hy : r₀ y = z.val) (hv : f₁ v.val = e₀ y) :
    cechHOneEquivOfAcyclicMiddle d₀ d₁ e₀ e₁ s₀ f₀ f₁ f₂ r₀ r₁ hd hf₀ hf₁ hr₀ hi₁ hi₂ hx₀ hx₁ hSurj hMiddle
        ((cechZeroCyclesMap e₀ s₀ r₀ r₁ hr₀).range.mkQ z) =
      (cechOneBoundaries d₀ d₁ hd).range.mkQ v :=
  (cechHOneEquivOfAcyclicMiddleWithLift d₀ d₁ e₀ e₁ s₀ f₀ f₁ f₂ r₀ r₁ hd hf₀ hf₁ hr₀ hi₁ hi₂ hx₀ hx₁ hSurj hMiddle).property z y v hy hv

end

end Uniruledness.AbelianCover
