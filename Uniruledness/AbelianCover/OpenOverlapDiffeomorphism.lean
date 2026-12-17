import Uniruledness.AbelianCover.OpenOverlapManifold
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! Identify a smooth open-overlap gluing with an existing manifold. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped ContDiff Manifold

noncomputable section

universe u

variable {E F M N P : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace E N]
  [TopologicalSpace P] [ChartedSpace F P]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [IsManifold 𝓘(ℝ, F) ∞ P]

private abbrev Model (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)

/-- Both gluing inclusions are local diffeomorphisms for the glued atlas. -/
theorem openOverlapGlue_isLocalDiffeomorph_inclusions (e : OpenPartialHomeomorph M N)
    (he : ContMDiffOn (Model E) (Model E) ∞ e e.source)
    (hei : ContMDiffOn (Model E) (Model E) ∞ e.symm e.target) :
    letI := openOverlapChartedSpace (E := E) e
    IsLocalDiffeomorph (Model E) (Model E) ∞ (openOverlapGlueInl e) ∧
      IsLocalDiffeomorph (Model E) (Model E) ∞ (openOverlapGlueInr e) := by
  let := openOverlapChartedSpace (E := E) e
  let := openOverlapGlue_isManifold e he hei
  exact ⟨isLocalDiffeomorph_of_lifted_charts_withCorners (Model E) (openOverlapGlueInl_isOpenEmbedding e)
      (fun c hc => Or.inl ⟨c, hc, rfl⟩),
    isLocalDiffeomorph_of_lifted_charts_withCorners (Model E) (openOverlapGlueInr_isOpenEmbedding e)
      (fun c hc => Or.inr ⟨c, hc, rfl⟩)⟩

omit [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [IsManifold 𝓘(ℝ, F) ∞ P] in
/-- A lifted map is a local diffeomorphism at the image of a source
point when both the inclusion and the map on that piece are. -/
theorem localDiffeomorph_lift_from_piece {a : M → N} {f : M → P} {lift : N → P}
    (hF : ∀ x, lift (a x) = f x) (x : M)
    (ha : IsLocalDiffeomorphAt (Model E) (Model E) ∞ a x)
    (hf : IsLocalDiffeomorphAt (Model E) (Model F) ∞ f x) :
    IsLocalDiffeomorphAt (Model E) (Model F) ∞ lift (a x) := by
  obtain ⟨A, hx, hA⟩ := ha
  obtain ⟨B, hx', hB⟩ := hf
  have hAx : a x = A x := hA hx
  refine ⟨A.symm.trans B, ?_, ?_⟩
  · change a x ∈ A.target ∧ A.symm (a x) ∈ B.source
    refine ⟨hAx.symm ▸ A.map_source hx, ?_⟩
    have hLeft : A.symm (a x) = x := (congrArg A.symm hAx).trans (A.left_inv hx)
    exact hLeft.symm ▸ hx'
  · intro y hy
    have hY : y ∈ A.target := hy.1
    have hy' : A.symm y ∈ A.source := A.map_target hY
    have hAY : a (A.symm y) = y := (hA hy').trans (A.right_inv hY)
    change lift y = B (A.symm y)
    calc
      lift y = lift (a (A.symm y)) := (congrArg lift hAY).symm
      _ = f (A.symm y) := hF _
      _ = B (A.symm y) := hB hy.2

set_option maxHeartbeats 2300000 in
omit [IsManifold 𝓘(ℝ, F) ∞ P] in

/-- An existing smooth manifold covered by the two pieces, with
exactly the prescribed overlap, is diffeomorphic to the glued manifold. -/
theorem exists_openOverlapGlue_diffeomorph_of_open_cover
    (e : OpenPartialHomeomorph M N)
    (he : ContMDiffOn (Model E) (Model E) ∞ e e.source)
    (hei : ContMDiffOn (Model E) (Model E) ∞ e.symm e.target)
    (f : M → P) (g : N → P)
    (hf : Injective f) (hg : Injective g)
    (hfD : IsLocalDiffeomorph (Model E) (Model F) ∞ f)
    (hgD : IsLocalDiffeomorph (Model E) (Model F) ∞ g)
    (hEq : ∀ x y, f x = g y ↔ x ∈ e.source ∧ e x = y)
    (hCover : ∀ z : P, z ∈ range f ∪ range g) :
    letI := openOverlapChartedSpace (E := E) e
    letI := openOverlapGlue_isManifold e he hei
    ∃ D : OpenOverlapGlue e ≃ₘ^∞⟮Model E, Model F⟯ P,
      (∀ x, D (openOverlapGlueInl e x) = f x) ∧ (∀ y, D (openOverlapGlueInr e y) = g y) := by
  classical
  let := openOverlapChartedSpace (E := E) e
  let := openOverlapGlue_isManifold e he hei
  let l := openOverlapGlueInl e
  let r := openOverlapGlueInr e
  let q : M ⊕ N → OpenOverlapGlue e := Sum.elim l r
  let p : M ⊕ N → P := Sum.elim f g
  have hl := openOverlapGlueInl_isOpenEmbedding e
  have hr := openOverlapGlueInr_isOpenEmbedding e
  have hq : Surjective q := by
    intro z
    rcases openOverlapGlue_cover e z with ⟨x, hx⟩ | ⟨y, hy⟩
    · exact ⟨Sum.inl x, hx⟩
    · exact ⟨Sum.inr y, hy⟩
  have hp : Surjective p := by
    intro z
    rcases hCover z with ⟨x, hx⟩ | ⟨y, hy⟩
    · exact ⟨Sum.inl x, hx⟩
    · exact ⟨Sum.inr y, hy⟩
  have hRel (x y : M ⊕ N) : q x = q y ↔ p x = p y := by
    cases x with
    | inl a =>
      cases y with
      | inl b => exact ⟨fun h => congrArg f (hl.injective h), fun h => congrArg l (hf h)⟩
      | inr b => exact (openOverlapGlueInl_eq_inr_iff e a b).trans (hEq a b).symm
    | inr a =>
      cases y with
      | inl b => exact eq_comm.trans ((openOverlapGlueInl_eq_inr_iff e b a).trans ((hEq b a).symm.trans eq_comm))
      | inr b => exact ⟨fun h => congrArg g (hr.injective h), fun h => congrArg r (hg h)⟩
  let gluedMap := p ∘ surjInv hq
  have hRight := rightInverse_surjInv hq
  have hF (x : M ⊕ N) : gluedMap (q x) = p x := (hRel _ _).mp (hRight (q x))
  have hFl (x : M) : gluedMap (l x) = f x := hF (Sum.inl x)
  have hFr (y : N) : gluedMap (r y) = g y := hF (Sum.inr y)
  have hFbij : Bijective gluedMap := by
    refine ⟨?_, fun z => ?_⟩
    · intro x y h
      obtain ⟨a, rfl⟩ := hq x
      obtain ⟨b, rfl⟩ := hq y
      rw [hF, hF] at h
      exact (hRel a b).mpr h
    · obtain ⟨a, rfl⟩ := hp z
      exact ⟨q a, hF a⟩
  obtain ⟨hlD, hrD⟩ := openOverlapGlue_isLocalDiffeomorph_inclusions e he hei
  have hFD : IsLocalDiffeomorph (Model E) (Model F) ∞ gluedMap := by
    intro z
    rcases openOverlapGlue_cover e z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact localDiffeomorph_lift_from_piece hFl x (hlD x) (hfD x)
    · exact localDiffeomorph_lift_from_piece hFr y (hrD y) (hgD y)
  exact ⟨hFD.diffeomorphOfBijective hFbij, hFl, hFr⟩

/-- Diffeomorphisms of the two pieces induce a diffeomorphism
of the gluings when they identify the open overlap maps. -/
theorem exists_openOverlapGlue_diffeomorph_of_piece_diffeomorphs
    {M' N' : Type u} [TopologicalSpace M'] [TopologicalSpace N']
    [ChartedSpace E M'] [ChartedSpace E N']
    [IsManifold (Model E) ∞ M'] [IsManifold (Model E) ∞ N']
    (e : OpenPartialHomeomorph M N) (e' : OpenPartialHomeomorph M' N')
    (he : ContMDiffOn (Model E) (Model E) ∞ e e.source)
    (hei : ContMDiffOn (Model E) (Model E) ∞ e.symm e.target)
    (he' : ContMDiffOn (Model E) (Model E) ∞ e' e'.source)
    (hei' : ContMDiffOn (Model E) (Model E) ∞ e'.symm e'.target)
    (A : M ≃ₘ^∞⟮Model E, Model E⟯ M') (B : N ≃ₘ^∞⟮Model E, Model E⟯ N')
    (hSource : ∀ x, A x ∈ e'.source ↔ x ∈ e.source)
    (hMatch : ∀ x ∈ e.source, e' (A x) = B (e x)) :
    letI := openOverlapChartedSpace (E := E) e
    letI := openOverlapChartedSpace (E := E) e'
    ∃ D : OpenOverlapGlue e ≃ₘ^∞⟮Model E, Model E⟯ OpenOverlapGlue e',
      (∀ x, D (openOverlapGlueInl e x) = openOverlapGlueInl e' (A x)) ∧
      (∀ y, D (openOverlapGlueInr e y) = openOverlapGlueInr e' (B y)) := by
  let := openOverlapChartedSpace (E := E) e'
  obtain ⟨hL, hR⟩ := openOverlapGlue_isLocalDiffeomorph_inclusions e' he' hei'
  apply exists_openOverlapGlue_diffeomorph_of_open_cover e he hei
    (openOverlapGlueInl e' ∘ A) (openOverlapGlueInr e' ∘ B)
    ((openOverlapGlueInl_isOpenEmbedding e').injective.comp A.injective)
    ((openOverlapGlueInr_isOpenEmbedding e').injective.comp B.injective)
  · intro x
    exact (A.isLocalDiffeomorph x).comp _ _ (hL (A x))
  · intro y
    exact (B.isLocalDiffeomorph y).comp _ _ (hR (B y))
  · intro x y
    change openOverlapGlueInl e' (A x) = openOverlapGlueInr e' (B y) ↔ _
    rw [openOverlapGlueInl_eq_inr_iff, hSource]
    exact and_congr_right fun hx => by
      rw [hMatch x hx]
      exact ⟨fun h => B.injective h, congrArg B⟩
  · intro z
    rcases openOverlapGlue_cover e' z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact Or.inl ⟨A.symm x, congrArg (openOverlapGlueInl e') (A.apply_symm_apply x)⟩
    · exact Or.inr ⟨B.symm y, congrArg (openOverlapGlueInr e') (B.apply_symm_apply y)⟩

end

end Uniruledness.AbelianCover
