import Uniruledness.AbelianCover.TransportedLoopNormalClosure

/-! Transport the kernel of an induced fundamental group
map to a chosen basepoint along a path in the source. -/

namespace Uniruledness.AbelianCover

open Function Path.Homotopic.Quotient

noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {a b : X}

set_option backward.isDefEq.respectTransparency false in
/-- Basepoint transport in the source and in the image
commutes with the induced fundamental group map. -/
theorem fundamentalGroup_map_commutes_with_basepoint_path
    (f : C(X, Y)) (r : Path a b) (g : FundamentalGroup X a) :
    FundamentalGroup.map f b (FundamentalGroup.fundamentalGroupMulEquivOfPath r g) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath (r.map f.continuous) (FundamentalGroup.map f a g) := by
  obtain ⟨p, hp⟩ := Quotient.exists_rep (FundamentalGroup.toPath g)
  have hg : g = FundamentalGroup.fromPath (mk p) :=
    (congrArg (fun w : Path.Homotopic.Quotient a a => FundamentalGroup.fromPath w) hp).symm
  rw [hg]
  have h₁ : FundamentalGroup.fundamentalGroupMulEquivOfPath r (FundamentalGroup.fromPath (mk p)) =
      transportedLoop r.symm p := by
    simpa only [transportedLoop, Path.symm_symm] using fundamentalGroup_conjugate_fromPath r.symm p
  have h₂ : FundamentalGroup.map f a (FundamentalGroup.fromPath (mk p)) =
      FundamentalGroup.fromPath (mk (p.map f.continuous)) := rfl
  have h₃ : FundamentalGroup.fundamentalGroupMulEquivOfPath (r.map f.continuous)
      (FundamentalGroup.fromPath (mk (p.map f.continuous))) =
      transportedLoop (r.map f.continuous).symm (p.map f.continuous) := by
    simpa only [transportedLoop, Path.symm_symm] using fundamentalGroup_conjugate_fromPath (r.map f.continuous).symm (p.map f.continuous)
  rw [h₁, h₂, h₃, fundamentalGroup_map_transportedLoop, Path.map_symm]

/-- A path in the source transports the kernel of the
induced map by its basepoint isomorphism. -/
theorem fundamentalGroup_map_ker_eq_of_basepoint_path (f : C(X, Y)) (r : Path a b) :
    (FundamentalGroup.map f b).ker =
      (FundamentalGroup.map f a).ker.map (FundamentalGroup.fundamentalGroupMulEquivOfPath r).toMonoidHom := by
  apply SetLike.ext
  intro g
  let D := FundamentalGroup.fundamentalGroupMulEquivOfPath r
  let F := FundamentalGroup.fundamentalGroupMulEquivOfPath (r.map f.continuous)
  obtain ⟨h, rfl⟩ := D.surjective g
  have he : FundamentalGroup.map f b (D h) = F (FundamentalGroup.map f a h) :=
    fundamentalGroup_map_commutes_with_basepoint_path f r h
  constructor
  · intro hk
    have he' : FundamentalGroup.map f b (D h) = 1 := hk
    refine ⟨h, ?_, rfl⟩
    change FundamentalGroup.map f a h = 1
    apply F.injective
    rw [← he, he', map_one]
  · rintro ⟨v, hv, hvh⟩
    have huv : v = h := D.injective hvh
    change FundamentalGroup.map f b (D h) = 1
    rw [he, ← huv, show FundamentalGroup.map f a v = 1 from hv, map_one]

end

end Uniruledness.AbelianCover
