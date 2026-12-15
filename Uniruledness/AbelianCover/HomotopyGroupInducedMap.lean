import Mathlib.Topology.Homotopy.HomotopyGroup

/-! Covariance of the cube model of the higher homotopy groups. -/

namespace Uniruledness.AbelianCover

open ContinuousMap
open scoped unitInterval Topology Topology.Homotopy

noncomputable section

variable {N X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {x : X} {y : Y} {z : Z}

private def postcomposeGenLoop (f : C(X, Y)) (hf : f x = y) (s : Ω^ N X x) : Ω^ N Y y :=
  ⟨f.comp s.1, fun t ht => (congrArg f (GenLoop.boundary s t ht)).trans hf⟩

private theorem postcomposeGenLoop_apply (f : C(X, Y)) (hf : f x = y) (s : Ω^ N X x) (u : I^N) :
    postcomposeGenLoop f hf s u = f (s u) := rfl

private theorem postcomposeGenLoop_homotopic (f : C(X, Y)) (hf : f x = y) {s t : Ω^ N X x}
    (h : GenLoop.Homotopic s t) : GenLoop.Homotopic (postcomposeGenLoop f hf s) (postcomposeGenLoop f hf t) := by
  obtain ⟨h⟩ := h
  exact ⟨h.compContinuousMap f⟩

private theorem postcomposeGenLoop_transAt [DecidableEq N] (f : C(X, Y)) (hf : f x = y) (i : N)
    (s t : Ω^ N X x) :
    postcomposeGenLoop f hf (GenLoop.transAt i s t) =
      GenLoop.transAt i (postcomposeGenLoop f hf s) (postcomposeGenLoop f hf t) := by
  apply GenLoop.ext
  intro u
  rw [postcomposeGenLoop_apply]
  simp only [GenLoop.transAt, GenLoop.coe_copy]
  split_ifs <;> rw [postcomposeGenLoop_apply]

private def homotopyGroupPostcompose (f : C(X, Y)) (hf : f x = y) :
    HomotopyGroup N X x → HomotopyGroup N Y y :=
  Quotient.map' (postcomposeGenLoop f hf) (fun _ _ h => postcomposeGenLoop_homotopic f hf h)

/-- A basepoint-preserving continuous map induces a homomorphism of the
homotopy groups defined by based cubes. -/
def homotopyGroupInducedMap [DecidableEq N] [Nonempty N] (f : C(X, Y)) (hf : f x = y) :
    HomotopyGroup N X x →* HomotopyGroup N Y y where
  toFun := homotopyGroupPostcompose f hf
  map_one' := by
    rw [HomotopyGroup.one_def, HomotopyGroup.one_def]
    change (⟦postcomposeGenLoop f hf GenLoop.const⟧ : HomotopyGroup N Y y) = ⟦GenLoop.const⟧
    congr 1
    exact GenLoop.ext _ _ fun _ => hf
  map_mul' := by
    rintro ⟨s⟩ ⟨t⟩
    let i := Classical.arbitrary N
    let s₀ : HomotopyGroup N X x := ⟦s⟧
    let t₀ : HomotopyGroup N X x := ⟦t⟧
    let s₁ := postcomposeGenLoop f hf s
    let t₁ := postcomposeGenLoop f hf t
    let u : HomotopyGroup N X x := ⟦GenLoop.transAt i t s⟧
    let v : HomotopyGroup N Y y := ⟦GenLoop.transAt i t₁ s₁⟧
    have hS : s₀ * t₀ = u := HomotopyGroup.mul_spec (i := i)
    have hT : homotopyGroupPostcompose f hf s₀ * homotopyGroupPostcompose f hf t₀ = v :=
      HomotopyGroup.mul_spec (i := i)
    have hV : homotopyGroupPostcompose f hf u = v := by
      change (⟦postcomposeGenLoop f hf (GenLoop.transAt i t s)⟧ : HomotopyGroup N Y y) =
        ⟦GenLoop.transAt i t₁ s₁⟧
      exact congrArg Quotient.mk' (postcomposeGenLoop_transAt f hf i t s)
    exact (congrArg (homotopyGroupPostcompose f hf) hS).trans (hV.trans hT.symm)

/-- The induced homomorphism depends only on the pointwise based map. -/
theorem homotopyGroupInducedMap_congr [DecidableEq N] [Nonempty N]
    {f g : C(X, Y)} (h : ∀ x, f x = g x) (hf : f x = y) (hg : g x = y) :
    homotopyGroupInducedMap (N := N) f hf = homotopyGroupInducedMap g hg := by
  have hEq : f = g := ContinuousMap.ext h
  subst g
  rfl

/-- On a generalized loop, the induced homomorphism is given by
postcomposition of its representative. -/
theorem homotopyGroupInducedMap_mk [DecidableEq N] [Nonempty N]
    (f : C(X, Y)) (hf : f x = y) (p : GenLoop N X x) :
    homotopyGroupInducedMap f hf (Quotient.mk'' p) =
      Quotient.mk'' (⟨f.comp (p : C(N → I, X)),
        fun z hz => (congrArg f (GenLoop.boundary p z hz)).trans hf⟩ : GenLoop N Y y) :=
  rfl

@[simp]
theorem homotopyGroupInducedMap_id [DecidableEq N] [Nonempty N] :
    homotopyGroupInducedMap (N := N) (ContinuousMap.id X) (rfl : ContinuousMap.id X x = x) = MonoidHom.id _ := by
  ext s
  induction s using Quotient.inductionOn with
  | _ t =>
    change (⟦postcomposeGenLoop (ContinuousMap.id X) rfl t⟧ : HomotopyGroup N X x) = ⟦t⟧
    rfl

theorem homotopyGroupInducedMap_comp [DecidableEq N] [Nonempty N]
    (f : C(X, Y)) (hf : f x = y) (g : C(Y, Z)) (hg : g y = z) :
    homotopyGroupInducedMap (N := N) (g.comp f) ((congrArg g hf).trans hg) =
      (homotopyGroupInducedMap (N := N) g hg).comp (homotopyGroupInducedMap f hf) := by
  ext s
  induction s using Quotient.inductionOn with
  | _ t =>
    change (⟦postcomposeGenLoop (g.comp f) ((congrArg g hf).trans hg) t⟧ : HomotopyGroup N Z z) =
      ⟦postcomposeGenLoop g hg (postcomposeGenLoop f hf t)⟧
    rfl

end

end Uniruledness.AbelianCover
