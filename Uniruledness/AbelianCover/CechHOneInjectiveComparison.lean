import Uniruledness.AbelianCover.CechAcyclicMiddleConnecting

/-!
# First Čech cohomology embeds in the global cokernel
-/

namespace Uniruledness.AbelianCover

noncomputable section

variable {R A₀ A₁ A₂ B₀ B₁ B₂ C₀ C₁ : Type*} [CommRing R]
variable [AddCommGroup A₀] [Module R A₀] [AddCommGroup A₁] [Module R A₁]
variable [AddCommGroup A₂] [Module R A₂] [AddCommGroup B₀] [Module R B₀]
variable [AddCommGroup B₁] [Module R B₁] [AddCommGroup B₂] [Module R B₂]
variable [AddCommGroup C₀] [Module R C₀] [AddCommGroup C₁] [Module R C₁]

set_option maxHeartbeats 7800000 in
set_option backward.isDefEq.respectTransparency false in
/-- In a termwise left-exact sequence whose middle complex is acyclic
in degree one, first cohomology injects into the quotient of right
zero-cocycles by the image of middle zero-cocycles. -/
def cechHOneInjectiveComparison
    (d₀ : A₀ →ₗ[R] A₁) (d₁ : A₁ →ₗ[R] A₂) (e₀ : B₀ →ₗ[R] B₁) (e₁ : B₁ →ₗ[R] B₂)
    (s₀ : C₀ →ₗ[R] C₁) (f₀ : A₀ →ₗ[R] B₀) (f₁ : A₁ →ₗ[R] B₁) (f₂ : A₂ →ₗ[R] B₂)
    (r₀ : B₀ →ₗ[R] C₀) (r₁ : B₁ →ₗ[R] C₁)
    (hd : ∀ x, d₁ (d₀ x) = 0)
    (hf₀ : ∀ x, f₁ (d₀ x) = e₀ (f₀ x)) (hf₁ : ∀ x, f₂ (d₁ x) = e₁ (f₁ x))
    (hr₀ : ∀ x, r₁ (e₀ x) = s₀ (r₀ x))
    (hi₁ : Function.Injective f₁) (hx₀ : Function.Exact f₀ r₀) (hx₁ : Function.Exact f₁ r₁)
    (hMiddle : Function.Exact e₀ e₁) :
    {L : CechHOne d₀ d₁ hd →ₗ[R] (↥s₀.ker ⧸ (cechZeroCyclesMap e₀ s₀ r₀ r₁ hr₀).range) //
      Function.Injective L ∧
        ∀ (v : d₁.ker) (y : B₀) (hy : e₀ y = f₁ v.val),
          L ((cechOneBoundaries d₀ d₁ hd).range.mkQ v) =
            (cechZeroCyclesMap e₀ s₀ r₀ r₁ hr₀).range.mkQ
              ⟨r₀ y, by
                change s₀ (r₀ y) = 0
                rw [← hr₀, hy]
                exact (hx₁ _).mpr ⟨v.val, rfl⟩⟩} := by
  let p := (cechOneBoundaries d₀ d₁ hd).range
  let J := cechZeroCyclesMap e₀ s₀ r₀ r₁ hr₀
  have hPrimitive (v : d₁.ker) : ∃ b : B₀, e₀ b = f₁ v.val := by
    apply (hMiddle _).mp
    rw [← hf₁, LinearMap.mem_ker.mp v.property, map_zero]
  choose b hb using hPrimitive
  let q (y : B₀) (hy : s₀ (r₀ y) = 0) : s₀.ker := ⟨r₀ y, hy⟩
  have hClosed (v : d₁.ker) (y : B₀) (hy : e₀ y = f₁ v.val) : s₀ (r₀ y) = 0 := by
    rw [← hr₀, hy]
    exact (hx₁ _).mpr ⟨v.val, rfl⟩
  let z (v : d₁.ker) : s₀.ker := q (b v) (hClosed v _ (hb v))
  have hChoice (v : d₁.ker) (y : B₀) (hy : e₀ y = f₁ v.val) :
      J.range.mkQ (z v) = J.range.mkQ (q y (hClosed v y hy)) := by
    have hDiff : e₀ (b v - y) = 0 := by rw [map_sub, hb, hy, sub_self]
    have hZ : z v - q y (hClosed v y hy) = J ⟨b v - y, hDiff⟩ := by
      apply Subtype.ext
      change r₀ (b v) - r₀ y = r₀ (b v - y)
      rw [map_sub]
    apply sub_eq_zero.mp
    rw [← map_sub, hZ]
    exact (Submodule.Quotient.mk_eq_zero J.range).mpr ⟨_, rfl⟩
  let δ : d₁.ker →ₗ[R] (↥s₀.ker ⧸ J.range) :=
    { toFun := fun v => J.range.mkQ (z v)
      map_add' := fun v w => by
        have h := hChoice (v + w) (b v + b w) (by
          change e₀ (b v + b w) = f₁ (v.val + w.val)
          rw [map_add, map_add, hb, hb])
        rw [← J.range.mkQ.map_add]
        refine h.trans (congrArg J.range.mkQ (Subtype.ext ?_))
        exact r₀.map_add _ _
      map_smul' := fun a v => by
        have h := hChoice (a • v) (a • b v) (by
          change e₀ (a • b v) = f₁ (a • v.val)
          rw [map_smul, map_smul, hb])
        rw [← J.range.mkQ.map_smul]
        refine h.trans (congrArg J.range.mkQ (Subtype.ext ?_))
        exact r₀.map_smul _ _ }
  have hRange : p ≤ δ.ker := by
    rintro _ ⟨x, rfl⟩
    let v := cechOneBoundaries d₀ d₁ hd x
    have h := hChoice v (f₀ x) (hf₀ x).symm
    change δ v = 0
    rw [show δ v = J.range.mkQ (z v) from rfl, h]
    have hx : q (f₀ x) (hClosed v (f₀ x) (hf₀ x).symm) = 0 := by
      apply Subtype.ext
      exact (hx₀ _).mpr ⟨x, rfl⟩
    rw [hx, map_zero]
  let L := p.liftQ δ hRange
  refine ⟨L, (injective_iff_map_eq_zero L).mpr ?_, ?_⟩
  · intro w hw
    obtain ⟨v, rfl⟩ := p.mkQ_surjective w
    change J.range.mkQ (z v) = 0 at hw
    obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero J.range).mp hw
    have hEq : r₀ y.val = r₀ (b v) := congrArg Subtype.val hy
    have hB : r₀ (b v - y.val) = 0 := by rw [map_sub, hEq, sub_self]
    obtain ⟨x, hx⟩ := (hx₀ _).mp hB
    have hX : d₀ x = v.val := by
      apply hi₁
      rw [hf₀, hx, map_sub, hb, LinearMap.mem_ker.mp y.property, sub_zero]
    exact (Submodule.Quotient.mk_eq_zero p).mpr ⟨x, Subtype.ext hX⟩
  · intro v y hy
    exact hChoice v y hy

end

end Uniruledness.AbelianCover
