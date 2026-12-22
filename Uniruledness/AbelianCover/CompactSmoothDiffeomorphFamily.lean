import Uniruledness.AbelianCover.ZeroSectionLocalDiffeomorph
import Uniruledness.AbelianCover.CompactLocalDiffeomorphNeighborhood

/-! A compact manifold has one parameter neighborhood in which
every member of a smooth family near the identity is a
diffeomorphism. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {F P M : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)

set_option maxHeartbeats 4800000 in
/-- A smooth family which starts at the identity determines a
smooth family of inverses on a common open neighborhood of
the initial parameter. -/
theorem exists_compact_smooth_diffeomorph_family
    (F₀ : M × P → M) {R : Set (M × P)} (hR : IsOpen R) (hRC : ∀ x : M, (x, (0 : P)) ∈ R)
    (hF : ContMDiffOn ((Model F).prod (Model P)) (Model F) ∞ F₀ R)
    (hF₀ : ∀ x : M, F₀ (x, 0) = x) :
    ∃ (U : Set P) (S : OpenPartialHomeomorph (M × P) (M × P)),
      IsOpen U ∧ (0 : P) ∈ U ∧
      S.source = (univ : Set M) ×ˢ U ∧ S.target = (univ : Set M) ×ˢ U ∧
      S.source ⊆ R ∧
      ContMDiffOn ((Model F).prod (Model P)) ((Model F).prod (Model P)) ∞ S S.source ∧
      ContMDiffOn ((Model F).prod (Model P)) ((Model F).prod (Model P)) ∞ S.symm S.target ∧
      ∀ z ∈ S.source, S z = (F₀ z, z.2) := by
  let C := (univ : Set M) ×ˢ ({0} : Set P)
  let G (z : M × P) := (F₀ z, z.2)
  have hC : IsCompact C := isCompact_univ.prod isCompact_singleton
  have hCR : C ⊆ R := by
    rintro ⟨x, p⟩ ⟨_, hp⟩
    change p = 0 at hp
    subst p
    exact hRC x
  have hG : ContMDiffOn ((Model F).prod (Model P)) ((Model F).prod (Model P)) ∞ G R :=
    hF.prodMk contMDiff_snd.contMDiffOn
  have hG₀ (x : M) : G (x, 0) = (x, 0) := Prod.ext (hF₀ x) rfl
  have hGC : EqOn G id C := by
    rintro ⟨x, p⟩ ⟨_, hp⟩
    change p = 0 at hp
    subst p
    exact hG₀ x
  have hGInj := injective_id.injOn.congr hGC.symm
  have hLoc : IsLocalDiffeomorphOn ((Model F).prod (Model P)) ((Model F).prod (Model P)) ∞ G C := by
    rintro ⟨⟨x, p⟩, _, hp⟩
    change p = 0 at hp
    subst p
    apply isLocalDiffeomorphAt_fixedZeroSection_of_vertical (E := F) G x hR (hRC x) hG
      (Filter.Eventually.of_forall hG₀)
    change Injective (mfderiv (Model P) (Model P) (id : P → P) 0)
    rw [mfderiv_id]
    exact injective_id
  obtain ⟨T, hTS, hTR, _, hTG, hT, hTi⟩ :=
    exists_openPartialHomeomorph_near_compact ((Model F).prod (Model P)) ((Model F).prod (Model P))
      G hC hR hCR hGInj hLoc
  have hCT : C ⊆ T.target := by
    intro z hz
    have hy := T.map_source (hTS hz)
    rw [hTG, hGC hz] at hy
    exact hy
  obtain ⟨V, U, _, hU, hV, h0U, hVU⟩ :=
    generalized_tube_lemma isCompact_univ (isCompact_singleton (x := (0 : P)))
      (T.open_source.inter T.open_target) (show C ⊆ T.source ∩ T.target from fun z hz => ⟨hTS hz, hCT hz⟩)
  have hA : (univ : Set M) ×ˢ U ⊆ T.source ∩ T.target := by
    have hAll : V = univ := eq_univ_of_univ_subset hV
    exact hAll ▸ hVU
  let A := (univ : Set M) ×ˢ U
  have hMap : MapsTo T A A := by
    intro z hz
    refine ⟨mem_univ _, ?_⟩
    change (T z).2 ∈ U
    rw [hTG]
    exact hz.2
  have hMapInv : MapsTo T.symm A A := by
    intro z hz
    refine ⟨mem_univ _, ?_⟩
    have he : (T.symm z).2 = z.2 := by
      have hRight := congrArg (Prod.snd : M × P → P) (T.right_inv (hA hz).2)
      rwa [hTG] at hRight
    exact he.symm ▸ hz.2
  let S : OpenPartialHomeomorph (M × P) (M × P) :=
    { toFun := T
      invFun := T.symm
      source := A
      target := A
      map_source' := hMap
      map_target' := hMapInv
      left_inv' := fun z hz => T.left_inv (hA hz).1
      right_inv' := fun z hz => T.right_inv (hA hz).2
      open_source := isOpen_univ.prod hU
      open_target := isOpen_univ.prod hU
      continuousOn_toFun := T.continuousOn.mono (fun z hz => (hA hz).1)
      continuousOn_invFun := T.continuousOn_symm.mono (fun z hz => (hA hz).2) }
  exact ⟨U, S, hU, h0U (mem_singleton _), rfl, rfl, fun z hz => hTR (hA hz).1,
    hT.mono (fun z hz => (hA hz).1), hTi.mono (fun z hz => (hA hz).2),
    fun z _ => congrFun hTG z⟩

end

end Uniruledness.AbelianCover
