import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Uniruledness.AbelianCover.CompactFamilyGermGluing

/-! A common tubular radius from local inverse charts along a compact zero section. -/

namespace Uniruledness.AbelianCover

open Filter Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

variable {E F V H K P M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace H] [TopologicalSpace K]
  [TopologicalSpace P] [TopologicalSpace M] [ChartedSpace H P] [ChartedSpace K M]

/-- An injective local diffeomorphism on an open set gives an open chart
with a smooth inverse on its image. -/
theorem exists_openPartialHomeomorph_of_injOn_isLocalDiffeomorphOn
    [Nonempty P]
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K)
    {f : P → M} {U : Set P} (hU : IsOpen U) (hInj : InjOn f U) (hLoc : IsLocalDiffeomorphOn I J ∞ f U) :
    ∃ e : OpenPartialHomeomorph P M, e.source = U ∧ e.target = f '' U ∧ (e : P → M) = f ∧
      ContMDiffOn I J ∞ e e.source ∧ ContMDiffOn J I ∞ e.symm e.target := by
  classical
  let p := hInj.toPartialEquiv
  have hLocal := hLoc.isLocalHomeomorphOn
  have hImage (W : Set P) (hW : IsOpen W) (hWU : W ⊆ U) : IsOpen (f '' W) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x, hx, rfl⟩
    rw [← hLocal.map_nhds_eq (hWU hx)]
    change f ⁻¹' (f '' W) ∈ 𝓝 x
    exact mem_of_superset (hW.mem_nhds hx) fun y hy => mem_image_of_mem f hy
  have hOpen : IsOpenMap (p.source.domRestrict p) := by
    intro W hW
    have hW' : IsOpen (Subtype.val '' W) := hU.isOpenMap_subtype_val W hW
    have hSub : Subtype.val '' W ⊆ U := fun _ hx => by
      rcases hx with ⟨x, _, rfl⟩
      exact x.2
    have hEq : p.source.domRestrict p '' W = f '' (Subtype.val '' W) := by
      rw [image_image]
      rfl
    exact hEq ▸ hImage _ hW' hSub
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict p hLocal.continuousOn hOpen hU
  refine ⟨e, rfl, rfl, rfl, hLoc.contMDiffOn, ?_⟩
  intro y hy
  let x := e.symm y
  have hx : x ∈ U := e.map_target hy
  have hfx : f x = y := e.right_inv hy
  let h := hLoc ⟨x, hx⟩
  have hinv₀ : h.localInverse y = x := by
    rw [← hfx]
    exact h.localInverse_left_inv h.localInverse_mem_target
  have hinv : ContMDiffAt J I ∞ h.localInverse y := hfx ▸ h.contMDiffAt_localInverse
  have hNearU : ∀ᶠ y' in 𝓝 y, h.localInverse y' ∈ U :=
    hinv.continuousAt.eventually (by rw [hinv₀]; exact hU.mem_nhds hx)
  have hNearDom := h.localInverse_open_source.eventually_mem (hfx ▸ h.localInverse_mem_source)
  have heq : e.symm =ᶠ[𝓝 y] h.localInverse := by
    filter_upwards [hNearU, hNearDom] with y' hyU hyDom
    have hh := h.localInverse_right_inv hyDom
    change e (h.localInverse y') = y' at hh
    exact (congrArg e.symm hh).symm.trans (e.left_inv hyU)
  exact (hinv.congr_of_eventuallyEq heq).contMDiffWithinAt

/-- An endpoint map that is a local diffeomorphism along the zero section,
with injective restriction there, gives one open tubular chart of uniform
radius around a compact base. -/
theorem exists_compact_zeroSection_tube
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K) [CompactSpace P] [Nonempty P] [T2Space M]
    (f : P × V → M) (hZero : Function.Injective (fun p => f (p, 0)))
    (hLoc : ∀ p, IsLocalDiffeomorphAt (I.prod (𝓘(ℝ, V))) J ∞ f (p, 0)) {R : ℝ} (hR : 0 < R) :
    ∃ (r : ℝ) (e : OpenPartialHomeomorph (P × V) M), 0 < r ∧ r < R ∧
      e.source = (univ ×ˢ ball (0 : V) r) ∧ e.target = f '' e.source ∧ (e : P × V → M) = f ∧
      ContMDiffOn (I.prod (𝓘(ℝ, V))) J ∞ e e.source ∧
      ContMDiffOn J (I.prod (𝓘(ℝ, V))) ∞ e.symm e.target := by
  let K₀ : Set (P × V) := univ ×ˢ {0}
  have hK₀ : IsCompact K₀ := isCompact_univ.prod isCompact_singleton
  have hInj₀ : InjOn f K₀ := by
    rintro ⟨p, v⟩ ⟨_, hv⟩ ⟨q, w⟩ ⟨_, hw⟩ h
    change v = 0 at hv
    change w = 0 at hw
    subst v w
    exact congrArg (fun a => (a, 0)) (hZero h)
  have hD : IsLocalDiffeomorphOn (I.prod (𝓘(ℝ, V))) J ∞ f K₀ := by
    rintro ⟨⟨p, v⟩, _, hv⟩
    change v = 0 at hv
    subst v
    exact hLoc p
  obtain ⟨U, hU, hKU, hInj⟩ := hInj₀.exists_isOpen_superset hK₀
    (fun x hx => (hD ⟨x, hx⟩).contMDiffAt.continuousAt) (fun x hx => by
      obtain ⟨e, he, hEq⟩ := hD ⟨x, hx⟩
      exact ⟨e.source, e.open_source.mem_nhds he, e.toOpenPartialHomeomorph.injOn.congr hEq.symm⟩)
  let D := {x | IsLocalDiffeomorphAt (I.prod (𝓘(ℝ, V))) J ∞ f x}
  have hOpenD : IsOpen D := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨e, he, hEq⟩ := hx
    exact mem_of_superset (e.open_source.mem_nhds he) fun y hy => ⟨e, hy, hEq⟩
  obtain ⟨U₁, B, _, hB, hU₁, h₀B, hProd⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (hU.inter hOpenD) (show K₀ ⊆ U ∩ D from fun x hx => ⟨hKU hx, hD ⟨x, hx⟩⟩)
  obtain ⟨d, hd, hdB⟩ := Metric.mem_nhds_iff.mp (hB.mem_nhds (h₀B (mem_singleton (0 : V))))
  let r := min (R / 2) d
  have hr : 0 < r := lt_min (half_pos hR) hd
  have hrR : r < R := (min_le_left _ _).trans_lt (half_lt_self hR)
  have hSub : univ ×ˢ ball (0 : V) r ⊆ U ∩ D :=
    (prod_mono hU₁ ((ball_subset_ball (min_le_right _ _)).trans hdB)).trans hProd
  obtain ⟨e, he, ht, hf, h1, h2⟩ := exists_openPartialHomeomorph_of_injOn_isLocalDiffeomorphOn
    (I.prod (𝓘(ℝ, V))) J (isOpen_univ.prod isOpen_ball) (hInj.mono (hSub.trans inter_subset_left))
    (fun x => (hSub x.2).2)
  exact ⟨r, e, hr, hrR, he, ht.trans (congrArg (fun s => f '' s) he).symm, hf, h1, h2⟩

private theorem isLocalDiffeomorphAt_of_eq_germ
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K)
    {f g : P → M} {x : P} (h : IsLocalDiffeomorphAt I J ∞ g x) (he : f =ᶠ[𝓝 x] g) :
    IsLocalDiffeomorphAt I J ∞ f x := by
  obtain ⟨e, hx, he'⟩ := h
  obtain ⟨U, hU, hUo, hxU⟩ := mem_nhds_iff.mp he
  let e' := e.toOpenPartialHomeomorph.restrOpen U hUo
  let e'' : PartialDiffeomorph I J P M ∞ :=
    { toPartialEquiv := e'.toPartialEquiv
      open_source := e'.open_source
      open_target := e'.open_target
      contMDiffOn_toFun := e.contMDiffOn_toFun.mono inter_subset_left
      contMDiffOn_invFun := e.contMDiffOn_invFun.mono inter_subset_left }
  exact ⟨e'', ⟨hx, hxU⟩, fun y hy => (hU hy.2).trans (he' hy.1)⟩

/-- Compatible local endpoints on a finite compact base cover glue to
one smooth embedded tube with uniform radius. -/
theorem exists_compact_tube_of_compatible_local_endpoints
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K)
    [CompactSpace P] [Nonempty P] [T2Space P] [T2Space M] {Λ : Type*} [Finite Λ]
    (K₀ : Λ → Set P) (hK : ∀ i, IsCompact (K₀ i)) (hCover : ∀ p, ∃ i, p ∈ K₀ i)
    (F : Λ → P × V → M) (s : P → M) (hs : Function.Injective s)
    (hZero : ∀ i, ∀ p ∈ K₀ i, F i (p, 0) = s p)
    (hLoc : ∀ i, ∀ p ∈ K₀ i, IsLocalDiffeomorphAt (I.prod (𝓘(ℝ, V))) J ∞ (F i) (p, 0))
    (hAgree : ∀ i j, ∀ p ∈ K₀ i ∩ K₀ j, F i =ᶠ[𝓝 (p, (0 : V))] F j)
    {R : ℝ} (hR : 0 < R) :
    ∃ (r : ℝ) (e : OpenPartialHomeomorph (P × V) M), 0 < r ∧ r < R ∧
      e.source = (univ ×ˢ ball (0 : V) r) ∧ (∀ p, e (p, 0) = s p) ∧
      ContMDiffOn (I.prod (𝓘(ℝ, V))) J ∞ e e.source ∧
      ContMDiffOn J (I.prod (𝓘(ℝ, V))) ∞ e.symm e.target ∧
      ∀ i, ∀ p ∈ K₀ i, ∀ v ∈ ball (0 : V) r, (e : P × V → M) =ᶠ[𝓝 (p, v)] F i := by
  obtain ⟨r₁, hr₁, G, hG⟩ := exists_compact_family_glue_of_eventuallyEq F K₀ hK hCover 0 hAgree
  have hG₀ (p : P) : G (p, 0) = s p := by
    obtain ⟨i, hi⟩ := hCover p
    exact (hG i p hi 0 (mem_ball_self hr₁)).self_of_nhds.trans (hZero i p hi)
  have hGLoc (p : P) : IsLocalDiffeomorphAt (I.prod (𝓘(ℝ, V))) J ∞ G (p, 0) := by
    obtain ⟨i, hi⟩ := hCover p
    exact isLocalDiffeomorphAt_of_eq_germ _ _ (hLoc i p hi) (hG i p hi 0 (mem_ball_self hr₁))
  have hInj : Function.Injective (fun p => G (p, 0)) := fun p q hpq => hs
    ((hG₀ p).symm.trans (hpq.trans (hG₀ q)))
  obtain ⟨r, e, hr, hrR, he, _, heG, hFwd, hInv⟩ := exists_compact_zeroSection_tube I J G hInj hGLoc
    (lt_min hR hr₁)
  refine ⟨r, e, hr, hrR.trans_le (min_le_left _ _), he, ?_, hFwd, hInv, ?_⟩
  · simpa only [heG] using hG₀
  · intro i p hp v hv
    rw [heG]
    exact hG i p hp v (ball_subset_ball (hrR.le.trans (min_le_right _ _)) hv)

end

end Uniruledness.AbelianCover
