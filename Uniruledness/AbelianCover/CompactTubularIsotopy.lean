import Uniruledness.AbelianCover.CompactIsotopyExtension
import Uniruledness.AbelianCover.CompactLocalDiffeomorphNeighborhood

/-! Realize a family of local tubular charts by an ambient diffeomorphism near the zero section. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set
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

set_option maxHeartbeats 5300000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- A time-preserving tubular motion that is locally invertible
along the compact zero section at a given time is realized by
ambient diffeomorphisms fixing a closed subset outside the motion. -/
theorem exists_ambientDiffeomorph_near_time_of_tubular_motion_fixing_closed
    (Φ : ℝ × (P × V) → ℝ × M) (t₀ : ℝ)
    {U : Set (ℝ × (P × V))} (hU : IsOpen U) (hTime : ∀ z ∈ U, (Φ z).1 = z.1)
    (hCoreInj : ∀ (t : ℝ) ⦃p q : P⦄, (t, (p, 0)) ∈ U → (t, (q, 0)) ∈ U →
      (Φ (t, (p, 0))).2 = (Φ (t, (q, 0))).2 → p = q)
    (hDomain : ∀ p, (t₀, (p, 0)) ∈ U)
    (hLoc : ∀ p, IsLocalDiffeomorphAt (Model (ℝ × (F × V))) (Model (ℝ × E)) ∞ Φ (t₀, (p, 0)))
    {S : Set M} (hS : IsClosed S) (hAway : ∀ z ∈ U, (Φ z).2 ∉ S) :
    ∃ ε > 0, ∃ r > 0, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
      (∀ p, (t, (p, 0)) ∈ U) ∧
      ∃ D : M ≃ₘ^∞⟮Model E, Model E⟯ M,
        (∀ p : P, ∀ v : V, ‖v‖ ≤ r → D (Φ (t₀, (p, v))).2 = (Φ (t, (p, v))).2) ∧
        ∀ x ∈ S, D x = x := by
  let L := {z | IsLocalDiffeomorphAt (Model (ℝ × (F × V))) (Model (ℝ × E)) ∞ Φ z}
  have hL : IsOpen L := isOpen_iff_mem_nhds.mpr fun z hz => by
    obtain ⟨T, hTz, hT⟩ := hz
    exact mem_of_superset (T.open_source.mem_nhds hTz) fun y hy => ⟨T, hy, hT⟩
  let zero (z : ℝ × P) := (z.1, (z.2, (0 : V)))
  have hZero : Continuous zero := continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
  let U₀ := zero ⁻¹' (L ∩ U)
  have hU₀ : IsOpen U₀ := (hL.inter hU).preimage hZero
  have hC₀ : ({t₀} : Set ℝ) ×ˢ (univ : Set P) ⊆ U₀ := by
    rintro ⟨t, p⟩ ⟨ht, _⟩
    change t = t₀ at ht
    subst t
    exact ⟨hLoc p, hDomain p⟩
  obtain ⟨A, N, hA, _, htA, hPN, hAN⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := t₀)) (isCompact_univ : IsCompact (univ : Set P))
      hU₀ hC₀
  obtain ⟨δ, hδ, hδA⟩ := Metric.mem_nhds_iff.mp (hA.mem_nhds (htA (mem_singleton t₀)))
  let ε := δ / 2
  have hε : 0 < ε := half_pos hδ
  let B := Icc (t₀ - ε) (t₀ + ε)
  have hBA : B ⊆ A := by
    intro t ht
    apply hδA
    rw [mem_ball, Real.dist_eq, abs_lt]
    have hlo := ht.1
    have hhi := ht.2
    dsimp [ε] at hlo hhi
    exact ⟨by linarith, by linarith⟩
  let C := B ×ˢ ((univ : Set P) ×ˢ ({0} : Set V))
  have hC : IsCompact C := isCompact_Icc.prod (isCompact_univ.prod isCompact_singleton)
  have hCU (z : ℝ × (P × V)) (hz : z ∈ C) : z ∈ L ∩ U := by
    rcases z with ⟨t, p, v⟩
    have hv : v = 0 := hz.2.2
    subst v
    have ht : t ∈ B := hz.1
    exact hAN (show (t, p) ∈ A ×ˢ N from ⟨hBA ht, hPN (mem_univ p)⟩)
  have hInj : InjOn Φ C := by
    rintro ⟨t, p, v⟩ hz ⟨u, q, w⟩ hw he
    have hv : v = 0 := hz.2.2
    have hw' : w = 0 := hw.2.2
    subst v w
    have h := congrArg Prod.fst he
    rw [hTime _ (hCU _ hz).2, hTime _ (hCU _ hw).2] at h
    change t = u at h
    subst u
    have hpq := hCoreInj t (hCU _ hz).2 (hCU _ hw).2 (congrArg Prod.snd he)
    subst q
    rfl
  have hCL : IsLocalDiffeomorphOn (Model (ℝ × (F × V))) (Model (ℝ × E)) ∞ Φ C := by
    intro z
    exact (hCU z.val z.property).1
  obtain ⟨T, hCT, hTU, _, hT, hTS, hTi⟩ := exists_openPartialHomeomorph_near_compact
    (Model (ℝ × (F × V))) (Model (ℝ × E)) Φ hC hU (fun z hz => (hCU z hz).2) hInj hCL
  let assoc (z : (ℝ × P) × V) := (z.1.1, (z.1.2, z.2))
  have hAssoc : Continuous assoc :=
    (continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨S, O, _, hO, hBS, h₀O, hSO⟩ := generalized_tube_lemma
    (isCompact_Icc.prod (isCompact_univ : IsCompact (univ : Set P))) isCompact_singleton
    (T.open_source.preimage hAssoc) (fun z hz => hCT ⟨hz.1.1, hz.1.2, hz.2⟩)
  obtain ⟨η, hη, hηO⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds (h₀O (mem_singleton (0 : V))))
  let r := η / 2
  let K := (univ : Set P) ×ˢ closedBall (0 : V) r
  have hK : IsCompact K := isCompact_univ.prod (isCompact_closedBall _ _)
  have hDom : B ×ˢ K ⊆ T.source := by
    rintro ⟨t, p, v⟩ ⟨ht, hp, hv⟩
    have hvO : v ∈ O := hηO (closedBall_subset_ball (half_lt_self hη) hv)
    exact hSO (show ((t, p), v) ∈ S ×ˢ O from ⟨hBS ⟨ht, hp⟩, hvO⟩)
  have hTimeT (z : ℝ × (P × V)) (hz : z ∈ T.source) : (T z).1 = z.1 := by
    rw [hT]
    exact hTime z (hTU hz)
  let : IsManifold (Model (F × V)) ∞ (P × V) := by
    rw [show Model (F × V) = (Model F).prod (Model V) from modelWithCornersSelf_prod]
    exact IsManifold.prod P V
  have ht₀ : t₀ ∈ Ioo (t₀ - ε) (t₀ + ε) := ⟨by linarith, by linarith⟩
  refine ⟨ε, hε, r, half_pos hη, ?_⟩
  intro t ht
  obtain ⟨D, hD, hDfix⟩ := exists_compactIsotopyExtension_between_times_fixing_closed T hTS hTi hTimeT
    hK ht₀ ht hDom hS (fun u hu p hp => by
      have hp' : (u, p) ∈ T.source := hDom (show (u, p) ∈ B ×ˢ K from ⟨hu, hp⟩)
      rw [hT]
      exact hAway _ (hTU hp'))
  refine ⟨fun p => hTU (hDom ⟨Ioo_subset_Icc_self ht, mem_univ p, mem_closedBall_self (half_pos hη).le⟩),
    D, (fun p v hv => ?_), hDfix⟩
  simpa only [hT] using hD (p, v) ⟨mem_univ _, by simpa only [mem_closedBall, dist_zero_right] using hv⟩

/-- A time-preserving tubular motion that is locally invertible
along the compact zero section at a given time is realized by
ambient diffeomorphisms for all sufficiently close times. -/
theorem exists_ambientDiffeomorph_near_time_of_tubular_motion
    (Φ : ℝ × (P × V) → ℝ × M) (t₀ : ℝ)
    {U : Set (ℝ × (P × V))} (hU : IsOpen U) (hTime : ∀ z ∈ U, (Φ z).1 = z.1)
    (hCoreInj : ∀ (t : ℝ) ⦃p q : P⦄, (t, (p, 0)) ∈ U → (t, (q, 0)) ∈ U →
      (Φ (t, (p, 0))).2 = (Φ (t, (q, 0))).2 → p = q)
    (hDomain : ∀ p, (t₀, (p, 0)) ∈ U)
    (hLoc : ∀ p, IsLocalDiffeomorphAt (Model (ℝ × (F × V))) (Model (ℝ × E)) ∞ Φ (t₀, (p, 0))) :
    ∃ ε > 0, ∃ r > 0, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
      (∀ p, (t, (p, 0)) ∈ U) ∧
      ∃ D : M ≃ₘ^∞⟮Model E, Model E⟯ M,
        ∀ p : P, ∀ v : V, ‖v‖ ≤ r → D (Φ (t₀, (p, v))).2 = (Φ (t, (p, v))).2 := by
  obtain ⟨ε, hε, r, hr, hMove⟩ := exists_ambientDiffeomorph_near_time_of_tubular_motion_fixing_closed
    Φ t₀ hU hTime hCoreInj hDomain hLoc (S := ∅) isClosed_empty (fun _ _ => notMem_empty _)
  refine ⟨ε, hε, r, hr, fun t ht => ?_⟩
  obtain ⟨hDom, D, hD, _⟩ := hMove t ht
  exact ⟨hDom, D, hD⟩

end

end Uniruledness.AbelianCover
