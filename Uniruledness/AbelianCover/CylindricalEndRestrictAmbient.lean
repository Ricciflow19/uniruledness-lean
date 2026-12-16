import Uniruledness.AbelianCover.ProperCylindricalEndHeight

/-! A cylindrical end contained in an open subset of its ambient
manifold remains a cylindrical end after restricting the ambient
manifold to that subset. -/

namespace Uniruledness.AbelianCover

open Function Set TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}

/-- The preimage of one open set in another open set. -/
def restrictAmbientOpen (A U : Opens M) : Opens U :=
  ⟨Subtype.val ⁻¹' (A : Set M), A.isOpen.preimage continuous_subtype_val⟩

/-- An ambient open subset lying in a second open subset has the
same smooth structure as its preimage there. -/
def restrictAmbientOpenDiffeomorph (A U : Opens M) (h : A ≤ U) :
    A ≃ₘ^∞⟮I, I⟯ restrictAmbientOpen A U := by
  let A' := restrictAmbientOpen A U
  let f (x : A) : A' := ⟨⟨x.val, h x.property⟩, x.property⟩
  let g (x : A') : A := ⟨x.val.val, x.property⟩
  refine
    { toFun := f, invFun := g, left_inv := fun _ => rfl, right_inv := fun _ => rfl
      contMDiff_toFun := ?_, contMDiff_invFun := ?_ }
  · exact (ContMDiff.subtypeVal_comp_iff A' f).mp (contMDiff_inclusion h)
  · exact (ContMDiff.subtypeVal_comp_iff A g).mp
      ((contMDiff_subtype_val (U := U)).comp (contMDiff_subtype_val (U := A')))

variable {E' H' P : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] [TopologicalSpace P] [ChartedSpace H' P]
  {I' : ModelWithCorners ℝ E' H'}

namespace ProperCylindricalEnd

variable {d : ℕ} {W : Type} [TopologicalSpace W] [ChartedSpace (Fin (d + 1) → ℝ) W]

/-- Restrict the ambient manifold to an open subset that contains
the whole cylindrical end. Closed tails are preserved by preimage. -/
def restrictAmbient (C : ProperCylindricalEnd (d := d) I' P W)
    (U : Opens W) (hU : C.region ≤ U) : ProperCylindricalEnd (d := d) I' P U := by
  let A' := restrictAmbientOpen C.region U
  let D := C.identify.trans (restrictAmbientOpenDiffeomorph C.region U hU)
  refine ⟨A', D, fun r hr => ?_⟩
  have he : (Subtype.val '' {x : A' | r ≤ (D.symm x).2.val} : Set U) =
      Subtype.val ⁻¹' C.closedTail r := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y.val.val, y.property⟩, hy, rfl⟩
    · rintro ⟨y, hy, he⟩
      have hx : x.val ∈ C.region := he ▸ y.property
      let z : A' := ⟨x, hx⟩
      have hz : (⟨z.val.val, z.property⟩ : C.region) = y := Subtype.ext he.symm
      exact ⟨z, show r ≤ C.time ⟨z.val.val, z.property⟩ by rw [hz]; exact hy, rfl⟩
  rw [he]
  exact (C.closed_tail r hr).preimage continuous_subtype_val

/-- The open tail computed in the restricted ambient manifold
is the preimage of the original open tail. -/
theorem restrictAmbient_openTail (C : ProperCylindricalEnd (d := d) I' P W)
    (U : Opens W) (hU : C.region ≤ U) (r : ℝ) :
    (C.restrictAmbient U hU).openTail r = Subtype.val ⁻¹' C.openTail r := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y.val.val, y.property⟩, hy, rfl⟩
  · rintro ⟨y, hy, he⟩
    have hx : x.val ∈ C.region := he ▸ y.property
    let z : (C.restrictAmbient U hU).region := ⟨x, hx⟩
    have hz : (⟨z.val.val, z.property⟩ : C.region) = y := Subtype.ext he.symm
    exact ⟨z, show r < C.time ⟨z.val.val, z.property⟩ by rw [hz]; exact hy, rfl⟩

end ProperCylindricalEnd

end

end Uniruledness.AbelianCover
