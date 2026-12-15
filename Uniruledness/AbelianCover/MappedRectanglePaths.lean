import Uniruledness.AbelianCover.OpenCoverSimplyConnectedPiece
import Mathlib.Analysis.Normed.Module.Connected

/-! The two edge routes between opposite corners of a rectangle
remain homotopic after mapping the rectangle into a subspace. -/

namespace Uniruledness.AbelianCover

open Set unitInterval

noncomputable section

variable {X : Type*} [TopologicalSpace X] {U : Set X}

/-- A linearly parametrized path through a real closed interval. -/
private def intervalSegment {a b : I} (hab : a ≤ b) :
    Path (⟨a.1, le_rfl, hab⟩ : Icc a.1 b.1) ⟨b.1, hab, le_rfl⟩ :=
  ⟨⟨Icc.convexComb _ _, Icc.continuous_convexComb _ _⟩,
    Icc.convexComb_zero _ _, Icc.convexComb_one _ _⟩

set_option maxHeartbeats 6800000 in
/-- If a map sends a rectangle into a subspace, the two routes around
its edges are homotopic in that subspace. -/
theorem mappedRectangle_edgePaths_homotopic
    (H : C(I × I, X)) {a b c d : I} (hab : a ≤ b) (hcd : c ≤ d)
    (hH : MapsTo H (Icc a b ×ˢ Icc c d) U)
    {u₀ u₁ u₂ u₃ : U}
    (s₀ : Path u₀ u₁) (s₁ : Path u₁ u₃) (s₂ : Path u₀ u₂) (s₃ : Path u₂ u₃)
    (h₀ : ∀ t : I, (s₀ t).1 = H (a, Icc.convexComb c d t))
    (h₁ : ∀ t : I, (s₁ t).1 = H (Icc.convexComb a b t, d))
    (h₂ : ∀ t : I, (s₂ t).1 = H (Icc.convexComb a b t, c))
    (h₃ : ∀ t : I, (s₃ t).1 = H (b, Icc.convexComb c d t)) :
    (s₀.trans s₁).Homotopic (s₂.trans s₃) := by
  let A := Icc a.1 b.1
  let B := Icc c.1 d.1
  let p := intervalSegment hab
  let q := intervalSegment hcd
  let a₀ : A := ⟨a.1, le_rfl, hab⟩
  let a₁ : A := ⟨b.1, hab, le_rfl⟩
  let b₀ : B := ⟨c.1, le_rfl, hcd⟩
  let b₁ : B := ⟨d.1, hcd, le_rfl⟩
  let iA (x : A) : I := ⟨x.1, a.2.1.trans x.2.1, x.2.2.trans b.2.2⟩
  let iB (x : B) : I := ⟨x.1, c.2.1.trans x.2.1, x.2.2.trans d.2.2⟩
  have hiA : Continuous iA := continuous_subtype_val.subtype_mk _
  have hiB : Continuous iB := continuous_subtype_val.subtype_mk _
  let F : C(A × B, U) :=
    ⟨fun z => ⟨H (iA z.1, iB z.2), hH ⟨z.1.2, z.2.2⟩⟩,
      (H.continuous.comp ((hiA.comp continuous_fst).prodMk (hiB.comp continuous_snd))).subtype_mk _⟩
  have hF₀ : u₀ = F (a₀, b₀) := Subtype.ext (s₀.source ▸ (h₀ 0).trans (by rw [Icc.convexComb_zero]; rfl))
  have hF₁ : u₁ = F (a₀, b₁) := Subtype.ext (s₀.target ▸ (h₀ 1).trans (by rw [Icc.convexComb_one]; rfl))
  have hF₂ : u₂ = F (a₁, b₀) := Subtype.ext (s₂.target ▸ (h₂ 1).trans (by rw [Icc.convexComb_one]; rfl))
  have hF₃ : u₃ = F (a₁, b₁) := Subtype.ext (s₃.target ▸ (h₃ 1).trans (by rw [Icc.convexComb_one]; rfl))
  let r₀ := (Path.refl a₀).prod q
  let r₁ := p.prod (Path.refl b₁)
  let r₂ := p.prod (Path.refl b₀)
  let r₃ := (Path.refl a₁).prod q
  have he₀ : (r₀.map F.continuous).cast hF₀ hF₁ = s₀ :=
    DFunLike.ext _ _ (fun t => Subtype.ext (h₀ t).symm)
  have he₁ : (r₁.map F.continuous).cast hF₁ hF₃ = s₁ :=
    DFunLike.ext _ _ (fun t => Subtype.ext (h₁ t).symm)
  have he₂ : (r₂.map F.continuous).cast hF₀ hF₂ = s₂ :=
    DFunLike.ext _ _ (fun t => Subtype.ext (h₂ t).symm)
  have he₃ : (r₃.map F.continuous).cast hF₂ hF₃ = s₃ :=
    DFunLike.ext _ _ (fun t => Subtype.ext (h₃ t).symm)
  let : ContractibleSpace A := (convex_Icc _ _).contractibleSpace ⟨a₀.1, a₀.2⟩
  let : ContractibleSpace B := (convex_Icc _ _).contractibleSpace ⟨b₀.1, b₀.2⟩
  let : SimplyConnectedSpace (A × B) := simplyConnectedSpace_prod_of_simplyConnected _ _
  have hom := (SimplyConnectedSpace.paths_homotopic (r₀.trans r₁) (r₂.trans r₃)).map F
  obtain ⟨hom'⟩ := hom.pathCast hF₀ hF₃
  refine ⟨hom'.cast ?_ ?_⟩
  · rw [Path.map_trans, Path.cast_trans _ _ hF₀ hF₁ hF₃, he₀, he₁]
  · rw [Path.map_trans, Path.cast_trans _ _ hF₀ hF₂ hF₃, he₂, he₃]

end

end Uniruledness.AbelianCover
