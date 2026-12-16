import Uniruledness.AbelianCover.CompactIsotopyExtension
import Uniruledness.AbelianCover.CompactLocalDiffeomorphNeighborhood

/-! Realize a family of local tubular charts by an ambient diffeomorphism near the zero section. -/

namespace Uniruledness.AbelianCover

open Function Metric Set
open scoped ContDiff Manifold

noncomputable section

variable {E F V M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
  [TopologicalSpace P] [ChartedSpace F P] [IsManifold 𝓘(ℝ, F) ∞ P] [CompactSpace P] [Nonempty P]

private abbrev Model (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)

local instance selfProductChartedSpace {G H X Y : Type*} [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace G X] [ChartedSpace H Y] :
    ChartedSpace (G × H) (X × Y) :=
  inferInstanceAs (ChartedSpace (ModelProd G H) (X × Y))

set_option maxHeartbeats 4700000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- A time-preserving family that is a local diffeomorphism along a
compact zero section and is injective there at every time can be extended to an
ambient diffeomorphism on a disk tube of uniform positive radius. -/
theorem exists_ambientDiffeomorph_of_moving_tubularIsotopy (Φ : ℝ × (P × V) → ℝ × M)
    {U : Set (ℝ × (P × V))} (hU : IsOpen U) (hTime : ∀ z ∈ U, (Φ z).1 = z.1)
    (hCoreInj : ∀ t ∈ Icc (-1 : ℝ) 2, Injective (fun p : P => (Φ (t, (p, 0))).2))
    (hDomain : ∀ t ∈ Icc (-1 : ℝ) 2, ∀ p, (t, (p, 0)) ∈ U)
    (hLoc : ∀ t ∈ Icc (-1 : ℝ) 2, ∀ p,
      IsLocalDiffeomorphAt (Model (ℝ × (F × V))) (Model (ℝ × E)) ∞ Φ (t, (p, 0))) :
    ∃ r > 0, ∃ D : M ≃ₘ^∞⟮Model E, Model E⟯ M,
      ∀ (p : P) (v : V), ‖v‖ ≤ r → D (Φ (0, (p, v))).2 = (Φ (1, (p, v))).2 := by
  let B := Icc (-1 : ℝ) 2
  let C : Set (ℝ × (P × V)) := B ×ˢ (univ ×ˢ {0})
  have hC : IsCompact C := isCompact_Icc.prod (isCompact_univ.prod isCompact_singleton)
  have hCU : C ⊆ U := by
    rintro ⟨t, p, v⟩ ⟨ht, _, hv⟩
    change v = 0 at hv
    subst v
    exact hDomain t ht p
  have hCInj : InjOn Φ C := by
    rintro ⟨t, p, v⟩ ⟨ht, _, hv⟩ ⟨u, q, w⟩ ⟨hu, _, hw⟩ h
    change v = 0 at hv
    change w = 0 at hw
    subst v w
    have hT := congrArg (Prod.fst : ℝ × M → ℝ) h
    rw [hTime _ (hDomain t ht p), hTime _ (hDomain u hu q)] at hT
    change t = u at hT
    subst u
    have hP : p = q := hCoreInj t ht (congrArg (Prod.snd : ℝ × M → M) h)
    exact Prod.ext rfl (Prod.ext hP rfl)
  have hCLoc : IsLocalDiffeomorphOn (Model (ℝ × (F × V))) (Model (ℝ × E)) ∞ Φ C := by
    rintro ⟨⟨t, p, v⟩, ht, _, hv⟩
    change v = 0 at hv
    subst v
    exact hLoc t ht p
  obtain ⟨T, hCT, hTU, _, hT, hSm, hInv⟩ := exists_openPartialHomeomorph_near_compact
    (Model (ℝ × (F × V))) (Model (ℝ × E)) Φ hC hU hCU hCInj hCLoc
  let assoc (z : (ℝ × P) × V) := (z.1.1, (z.1.2, z.2))
  have hAssoc : Continuous assoc :=
    (continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hOpen : IsOpen (assoc ⁻¹' T.source) := T.open_source.preimage hAssoc
  have hBase : (B ×ˢ (univ : Set P)) ×ˢ ({0} : Set V) ⊆ assoc ⁻¹' T.source :=
    fun x hx => hCT ⟨hx.1.1, hx.1.2, hx.2⟩
  obtain ⟨A, O, _, hO, hA, h₀O, hAO⟩ := generalized_tube_lemma
    (isCompact_Icc.prod (isCompact_univ : IsCompact (univ : Set P))) isCompact_singleton hOpen hBase
  obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds (h₀O (mem_singleton (0 : V))))
  let K := (univ : Set P) ×ˢ closedBall (0 : V) (r / 2)
  have hK : IsCompact K := isCompact_univ.prod (isCompact_closedBall _ _)
  have hDom : B ×ˢ K ⊆ T.source := by
    rintro ⟨t, p, v⟩ ⟨ht, hp, hv⟩
    have hvO : v ∈ O := hrO (closedBall_subset_ball (half_lt_self hr) hv)
    exact hAO (show ((t, p), v) ∈ A ×ˢ O from ⟨hA ⟨ht, hp⟩, hvO⟩)
  have hTimeT (z : ℝ × (P × V)) (hz : z ∈ T.source) : (T z).1 = z.1 := by
    rw [hT]
    exact hTime z (hTU hz)
  have hMan : IsManifold (Model (F × V)) ∞ (P × V) := by
    rw [show Model (F × V) = (Model F).prod (Model V) from modelWithCornersSelf_prod]
    exact IsManifold.prod P V
  let := hMan
  have hzero : (0 : ℝ) ∈ Ioo (-1) 2 := by norm_num
  have hone : (1 : ℝ) ∈ Ioo (-1) 2 := by norm_num
  obtain ⟨D, hD⟩ := exists_compactIsotopyExtension T hSm hInv hTimeT hK hzero hone hDom
  refine ⟨r / 2, half_pos hr, D, fun p v hv => ?_⟩
  simpa only [hT] using hD (p, v) ⟨mem_univ _, by simpa only [mem_closedBall, dist_zero_right] using hv⟩

set_option maxHeartbeats 4700000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- A time-preserving family that is a local diffeomorphism along a
compact zero section and fixes its embedding can be extended to an
ambient diffeomorphism on a disk tube of uniform positive radius. -/
theorem exists_ambientDiffeomorph_of_tubularIsotopy (Φ : ℝ × (P × V) → ℝ × M)
    (s : P → M) (hInj : Injective s)
    {U : Set (ℝ × (P × V))} (hU : IsOpen U) (hTime : ∀ z ∈ U, (Φ z).1 = z.1)
    (hZero : ∀ t ∈ Icc (-1 : ℝ) 2, ∀ p, Φ (t, (p, 0)) = (t, s p))
    (hDomain : ∀ t ∈ Icc (-1 : ℝ) 2, ∀ p, (t, (p, 0)) ∈ U)
    (hLoc : ∀ t ∈ Icc (-1 : ℝ) 2, ∀ p,
      IsLocalDiffeomorphAt (Model (ℝ × (F × V))) (Model (ℝ × E)) ∞ Φ (t, (p, 0))) :
    ∃ r > 0, ∃ D : M ≃ₘ^∞⟮Model E, Model E⟯ M,
      ∀ (p : P) (v : V), ‖v‖ ≤ r → D (Φ (0, (p, v))).2 = (Φ (1, (p, v))).2 := by
  apply exists_ambientDiffeomorph_of_moving_tubularIsotopy Φ hU hTime ?_ hDomain hLoc
  intro t ht p q he
  apply hInj
  simpa only [hZero t ht p, hZero t ht q] using he

end

end Uniruledness.AbelianCover
