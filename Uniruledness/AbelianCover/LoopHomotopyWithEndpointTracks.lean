import Uniruledness.AbelianCover.FundamentalGroupProductModels

/-! Transport loops through a homotopy by accounting for both endpoint paths. -/

namespace Uniruledness.AbelianCover

open Function Path.Homotopic.Quotient
open scoped unitInterval

noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- If a loop moves to a path in a source space and both
endpoint tracks lift there, its class lies in the image. -/
theorem loop_class_in_range_of_lifted_endpoint_tracks
    (j : C(X, Y)) (o : X) (p : Path (j o) (j o)) (g : C(I, X))
    (H : p.toContinuousMap.Homotopy (j.comp g))
    (r₀ : Path o (g 0)) (r₁ : Path o (g 1))
    (h₀ : ∀ t, j (r₀ t) = H (t, 0)) (h₁ : ∀ t, j (r₁ t) = H (t, 1)) :
    FundamentalGroup.fromPath (mk p) ∈ Set.range (FundamentalGroup.map j o) := by
  let q : Path (g 0) (g 1) := ⟨g, rfl, rfl⟩
  refine ⟨FundamentalGroup.fromPath (mk ((r₀.trans q).trans r₁.symm)), ?_⟩
  have hb : (p.trans (r₁.map j.continuous)).Homotopic
      ((r₀.map j.continuous).trans (q.map j.continuous)) := by
    have h := Path.Homotopic.map_trans_evalAt H Path.id
    let s₀ := (H.evalAt 0).cast p.source.symm rfl
    let s₁ := (H.evalAt 1).cast p.target.symm rfl
    have hs₀ : s₀ = r₀.map j.continuous := by
      ext t
      exact (h₀ t).symm
    have hs₁ : s₁ = r₁.map j.continuous := by
      ext t
      exact (h₁ t).symm
    have hp : (Path.id.map p.continuous).cast p.source.symm p.target.symm = p := by
      ext t
      rfl
    have hq : Path.id.map (j.comp g).continuous = q.map j.continuous := by
      ext t
      rfl
    obtain ⟨U⟩ := h
    refine ⟨(U.pathCast p.source.symm rfl).cast ?_ ?_⟩
    · exact (Path.cast_trans _ _ _ _ _).trans (congrArg₂ Path.trans hp hs₁)
    · exact (Path.cast_trans _ _ _ _ _).trans (congrArg₂ Path.trans hs₀ hq)
  have he := Path.Homotopic.Quotient.eq.mpr hb
  apply congrArg FundamentalGroup.fromPath
  change mk (((r₀.trans q).trans r₁.symm).map j.continuous) = mk p
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm, mk_trans, ← he,
    mk_trans, mk_symm, trans_assoc, trans_symm, trans_refl]

end

end Uniruledness.AbelianCover
