import Uniruledness.AbelianCover.TubularChartInterpolation
import Uniruledness.AbelianCover.CompactTubularIsotopy

/-! Compare two smooth framed tubes by an ambient diffeomorphism on a smaller tube. -/

namespace Uniruledness.AbelianCover

open Function Metric Set
open scoped ContDiff Manifold

noncomputable section

private theorem localDiffeomorphAt_comp
    {E F G H J K M N P : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace H] [TopologicalSpace J] [TopologicalSpace K]
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace J N]
    [TopologicalSpace P] [ChartedSpace K P]
    {I₁ : ModelWithCorners ℝ E H} {I₂ : ModelWithCorners ℝ F J} {I₃ : ModelWithCorners ℝ G K}
    {f : M → N} {g : N → P} {x : M}
    (hg : IsLocalDiffeomorphAt I₂ I₃ ∞ g (f x)) (hf : IsLocalDiffeomorphAt I₁ I₂ ∞ f x) :
    IsLocalDiffeomorphAt I₁ I₃ ∞ (g ∘ f) x := by
  obtain ⟨A, hx, hA⟩ := hf
  obtain ⟨B, hy, hB⟩ := hg
  refine ⟨A.trans B, ⟨hx, ?_⟩, ?_⟩
  · change A x ∈ B.source
    rwa [← hA hx]
  · intro y hy'
    change g (f y) = B (A y)
    exact (congrArg g (hA hy'.1)).trans (hB hy'.2)

variable {E V G M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [TopologicalSpace M] [ChartedSpace G M] [IsManifold 𝓘(ℝ, G) ∞ M] [T2Space M] [CompactSpace M]
  {m : ℕ} [Fact (Module.finrank ℝ E = m + 1)]

private abbrev Sphere (E : Type*) [NormedAddCommGroup E] := sphere (0 : E) 1
private abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin m)
private abbrev Model (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev Tube (E V : Type*) [NormedAddCommGroup E] := Sphere E × V
private abbrev TubeModel (m : ℕ) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  (𝓡 m).prod (Model V)
private abbrev TimeTubeModel (m : ℕ) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  ((Model ℝ).prod (𝓡 m)).prod (Model V)

local instance comparisonProductChartedSpace {H K P Q : Type*} [TopologicalSpace H] [TopologicalSpace K]
    [TopologicalSpace P] [TopologicalSpace Q] [ChartedSpace H P] [ChartedSpace K Q] :
    ChartedSpace (H × K) (P × Q) :=
  inferInstanceAs (ChartedSpace (ModelProd H K) (P × Q))

private def tubeTimeAssoc :
    (ℝ × Tube E V) ≃ₘ^∞⟮(Model ℝ).prod (TubeModel m V), TimeTubeModel m V⟯ ((ℝ × Sphere E) × V) where
  toEquiv := (Equiv.prodAssoc ℝ (Sphere E) V).symm
  contMDiff_toFun := (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
    (contMDiff_snd.comp contMDiff_snd)
  contMDiff_invFun := (contMDiff_fst.comp contMDiff_fst).prodMk
    ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)

set_option maxHeartbeats 7700000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- Two smooth tubes with the same zero section are ambiently
equivalent on a smaller disk when the straight interpolation of the
vertical differential stays invertible. -/
theorem exists_ambientDiffeomorph_align_tubularCharts
    (T₀ T₁ : OpenPartialHomeomorph (Tube E V) M)
    (hT₀ : ContMDiffOn (TubeModel m V) (Model G) ∞ T₀ T₀.source)
    (hT₁ : ContMDiffOn (TubeModel m V) (Model G) ∞ T₁ T₁.source)
    (hTi₁ : ContMDiffOn (Model G) (TubeModel m V) ∞ T₁.symm T₁.target)
    (hS₀ : ∀ p : Sphere E, (p, 0) ∈ T₀.source)
    (hS₁ : ∀ p : Sphere E, (p, 0) ∈ T₁.source)
    (hZero : ∀ p : Sphere E, T₀ (p, 0) = T₁ (p, 0))
    (p₀ : Sphere E)
    (hInjective : ∀ (p : Sphere E) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      Injective (fun v : V => (1 - s) • v + s •
        tubularTransitionVerticalDerivative (T₁.symm ∘ T₀) p v)) :
    ∃ r > 0, ∃ D : M ≃ₘ^∞⟮Model G, Model G⟯ M,
      ∀ (p : Sphere E) (v : V), ‖v‖ ≤ r → D (T₁ (p, v)) = T₀ (p, v) := by
  let T := T₀.trans T₁.symm
  have hT : ContMDiffOn (TubeModel m V) (TubeModel m V) ∞ T T.source :=
    hTi₁.comp (hT₀.mono inter_subset_left) (fun _ hz => hz.2)
  have hTS (p : Sphere E) : (p, 0) ∈ T.source := by
    refine ⟨hS₀ p, ?_⟩
    change T₀ (p, 0) ∈ T₁.target
    rw [hZero]
    exact T₁.map_source (hS₁ p)
  have hTZero (p : Sphere E) : T (p, 0) = (p, 0) := by
    change T₁.symm (T₀ (p, 0)) = _
    rw [hZero, T₁.left_inv (hS₁ p)]
  let A := tubeTimeAssoc (E := E) (V := V) (m := m)
  let B := tubularChartInterpolation T
  let U := (OpenPartialHomeomorph.refl ℝ).prod T₁
  let U' : PartialDiffeomorph ((Model ℝ).prod (TubeModel m V)) ((Model ℝ).prod (Model G))
      (ℝ × Tube E V) (ℝ × M) ∞ :=
    { toPartialEquiv := U.toPartialEquiv, open_source := U.open_source, open_target := U.open_target
      contMDiffOn_toFun := contMDiffOn_id.prodMap hT₁
      contMDiffOn_invFun := contMDiffOn_id.prodMap hTi₁ }
  let F : ℝ × Tube E V → ℝ × M := U ∘ A.symm ∘ B ∘ A
  have hFTime (x : ℝ × Tube E V) : (F x).1 = x.1 := rfl
  have hFZero (t : ℝ) (p : Sphere E) : F (t, (p, 0)) = (t, T₁ (p, 0)) := by
    have hB : B ((t, p), 0) = ((t, p), 0) :=
      tubularChartInterpolation_fixedZeroSection T hTZero t p
    change U (A.symm (B ((t, p), 0))) = _
    rw [hB]
    rfl
  have hFLoc (t : ℝ) (p : Sphere E) :
      IsLocalDiffeomorphAt (Model (ℝ × (Euc m × V))) (Model (ℝ × G)) ∞ F (t, (p, 0)) := by
    have hAc : IsLocalDiffeomorphAt ((Model ℝ).prod (TubeModel m V)) (TimeTubeModel m V) ∞ A (t, (p, 0)) :=
      A.isLocalDiffeomorph (t, (p, 0))
    have hBc : IsLocalDiffeomorphAt (TimeTubeModel m V) (TimeTubeModel m V) ∞ B (A (t, (p, 0))) :=
      tubularChartInterpolation_isLocalDiffeomorphAt T hT hTS hTZero hInjective t p
    have hAs : IsLocalDiffeomorphAt (TimeTubeModel m V) ((Model ℝ).prod (TubeModel m V)) ∞
        A.symm (B (A (t, (p, 0)))) := A.symm.isLocalDiffeomorph _
    have hC : A.symm (B (A (t, (p, 0)))) ∈ U'.source := by
      change A.symm (B ((t, p), 0)) ∈ U'.source
      rw [show B ((t, p), 0) = ((t, p), 0) from tubularChartInterpolation_fixedZeroSection T hTZero t p]
      exact ⟨mem_univ _, hS₁ p⟩
    have hUc := U'.isLocalDiffeomorphAt _ _ _ hC
    have hAB := localDiffeomorphAt_comp hBc hAc
    have hABA := localDiffeomorphAt_comp (f := B ∘ A) (g := (A.symm : _ → _)) hAs hAB
    have hFF := localDiffeomorphAt_comp (f := A.symm ∘ B ∘ A) (g := (U : _ → _)) hUc hABA
    rw [show Model (ℝ × (Euc m × V)) = (Model ℝ).prod (TubeModel m V) from by
      rw [show Model (ℝ × (Euc m × V)) = (Model ℝ).prod (Model (Euc m × V)) from modelWithCornersSelf_prod,
        show Model (Euc m × V) = TubeModel m V from modelWithCornersSelf_prod],
      show Model (ℝ × G) = (Model ℝ).prod (Model G) from modelWithCornersSelf_prod]
    exact hFF
  let : CompactSpace (Sphere E) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let : Nonempty (Sphere E) := ⟨p₀⟩
  obtain ⟨r, hr, D, hD⟩ := exists_ambientDiffeomorph_of_tubularIsotopy F
    (fun p => T₁ (p, 0)) (fun _ _ h => congrArg Prod.fst (T₁.injOn (hS₁ _) (hS₁ _) h))
    isOpen_univ (fun z _ => hFTime z) (fun t _ p => hFZero t p) (fun _ _ _ => mem_univ _)
    (fun t _ p => hFLoc t p)
  obtain ⟨P₀, O, _, hO, hP₀, h₀O, hPO⟩ := generalized_tube_lemma
    (isCompact_univ : IsCompact (univ : Set (Sphere E))) (isCompact_singleton : IsCompact ({0} : Set V))
    T.open_source (fun ⟨p, v⟩ hv => by
      have h : v = 0 := hv.2
      subst v
      exact hTS p)
  obtain ⟨δ, hδ, hδO⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds (h₀O (mem_singleton (0 : V))))
  refine ⟨min r (δ / 2), lt_min hr (half_pos hδ), D, ?_⟩
  intro p v hv
  have hSrc : (p, v) ∈ T.source := hPO ⟨hP₀ (mem_univ p), hδO
    (mem_ball_zero_iff.mpr ((hv.trans (min_le_right _ _)).trans_lt (half_lt_self hδ)))⟩
  have h₀ : (F (0, (p, v))).2 = T₁ (p, v) := by
    change (U (A.symm (B ((0, p), v)))).2 = _
    rw [show B ((0, p), v) = ((0, p), v) from tubularChartInterpolation_zero_time T p v]
    rfl
  have h₁ : (F (1, (p, v))).2 = T₀ (p, v) := by
    change (U (A.symm (B ((1, p), v)))).2 = _
    rw [show B ((1, p), v) = ((1, (T (p, v)).1), (T (p, v)).2) from
      tubularChartInterpolation_one_time T p v]
    change T₁ (T₁.symm (T₀ (p, v))) = T₀ (p, v)
    exact T₁.right_inv hSrc.2
  rw [← h₀, ← h₁]
  exact hD p v (hv.trans (min_le_left _ _))

end

end Uniruledness.AbelianCover
