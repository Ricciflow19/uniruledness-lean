import Uniruledness.AbelianCover.CompactTubularIsotopy
import Uniruledness.AbelianCover.TimePreservingLocalDiffeomorph
import Uniruledness.AbelianCover.DisjointFramedCircleTubes

/-! Move a framed tube along a short segment of a smooth core isotopy. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

local instance shortTimeFramedCoreTransportDim : Fact (Module.finrank ℝ ℂ = 1 + 1) :=
  ⟨Complex.finrank_real_complex⟩

private abbrev Euc (r : ℕ) := EuclideanSpace ℝ (Fin r)
private abbrev J (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)

local instance shortTimeFramedCoreProductChartedSpace {G H X Y : Type*}
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace G X] [ChartedSpace H Y] : ChartedSpace (G × H) (X × Y) :=
  inferInstanceAs (ChartedSpace (ModelProd G H) (X × Y))

variable {M : Type} {r : ℕ}
  [TopologicalSpace M] [ChartedSpace (Euc (r + 1)) M] [IsManifold (J (Euc (r + 1))) ∞ M]
  [T2Space M] [CompactSpace M]

private abbrev Framed := FramedInteriorCircleTube (J (Euc (r + 1))) M r
private abbrev Tube (r : ℕ) := Circle × Euc r
private abbrev TubeModel (r : ℕ) := (𝓡 1).prod (J (Euc r))

set_option maxHeartbeats 6700000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- For nearby times, an ambient diffeomorphism moves the chosen
initial tube to its translated coordinates while fixing a closed
subset disjoint from the initial core. -/
theorem exists_ambientDiffeomorph_near_time_of_framed_core_isotopy_fixing_closed
    (g : ℝ × Circle → M) (hg : ContMDiff ((J ℝ).prod (𝓡 1)) (J (Euc (r + 1))) ∞ g)
    (hInj : ∀ t : ℝ, Injective (fun z : Circle => g (t, z)))
    (t₀ : ℝ) (A : Framed (M := M) (r := r)) (hCore : ∀ z, A.core z = g (t₀, z))
    {S : Set M} (hS : IsClosed S) (hAvoid : ∀ z : Circle, g (t₀, z) ∉ S) :
    ∃ ε > 0, ∃ R > 0, R < A.radius ∧
      ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), (∀ z, g (t, z) ∈ A.tube.target) ∧ ∃ D : M ≃ₘ^∞⟮J (Euc (r + 1)), J (Euc (r + 1))⟯ M,
        (∀ z v, ‖v‖ ≤ R → D (A.tube (z, v)) =
          A.tube ((A.tube.symm (g (t, z))).1, (A.tube.symm (g (t, z))).2 + v)) ∧
        ∀ x ∈ S, D x = x := by
  let J₀ := (J ℝ).prod (TubeModel r)
  let J₁ := (J ℝ).prod (J (Euc (r + 1)))
  let X := ℝ × Tube r
  let x₀ (q : X) := g (q.1, q.2.1)
  let U₀ := x₀ ⁻¹' A.tube.target
  let y (q : X) := A.tube.symm (x₀ q)
  let B (q : X) := (q.1, ((y q).1, (y q).2 + q.2.2))
  let T := (OpenPartialHomeomorph.refl ℝ).prod A.tube
  let T' : PartialDiffeomorph J₀ J₁ X (ℝ × M) ∞ :=
    { toPartialEquiv := T.toPartialEquiv, open_source := T.open_source, open_target := T.open_target,
      contMDiffOn_toFun := contMDiffOn_id.prodMap A.smooth,
      contMDiffOn_invFun := contMDiffOn_id.prodMap A.inv_smooth }
  let Φ := T ∘ B
  have hX : ContMDiff J₀ (J (Euc (r + 1))) ∞ x₀ :=
    hg.comp (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))
  have hU₀ : IsOpen U₀ := A.tube.open_target.preimage hX.continuous
  have hY : ContMDiffOn J₀ (TubeModel r) ∞ y U₀ :=
    A.inv_smooth.comp hX.contMDiffOn (fun _ h => h)
  have hB : ContMDiffOn J₀ J₀ ∞ B U₀ :=
    contMDiff_fst.contMDiffOn.prodMk
      ((contMDiff_fst.comp_contMDiffOn hY).prodMk
        ((contMDiff_snd.comp_contMDiffOn hY).add
          ((contMDiff_snd.comp contMDiff_snd).contMDiffOn)))
  let U := U₀ ∩ B ⁻¹' T.source
  have hU : IsOpen U := hB.continuousOn.isOpen_inter_preimage hU₀ T.open_source
  have hTSource (z : Circle) : (z, (0 : Euc r)) ∈ A.tube.source := by
    rw [A.tube_source]
    exact ⟨mem_univ _, mem_ball_self A.radius_pos⟩
  have hY₀ (z : Circle) (v : Euc r) : y (t₀, (z, v)) = (z, 0) := by
    change A.tube.symm (g (t₀, z)) = (z, 0)
    rw [← hCore z, ← A.tube_core z, A.tube.left_inv (hTSource z)]
  have hFixed (z : Tube r) : B (t₀, z) = (t₀, z) := by
    obtain ⟨z, v⟩ := z
    change (t₀, ((y (t₀, (z, v))).1, (y (t₀, (z, v))).2 + v)) = _
    rw [hY₀]
    simp
  have hIn₀ (z : Circle) : (t₀, (z, 0)) ∈ U₀ := by
    change g (t₀, z) ∈ A.tube.target
    rw [← hCore z, ← A.tube_core z]
    exact A.tube.map_source (hTSource z)
  have hIn (z : Circle) : (t₀, (z, 0)) ∈ U := by
    refine ⟨hIn₀ z, ?_⟩
    change B (t₀, (z, 0)) ∈ T.source
    rw [hFixed]
    exact ⟨mem_univ _, hTSource z⟩
  have hAtCore (t : ℝ) (z : Circle) (hz : (t, (z, 0)) ∈ U) : (Φ (t, (z, 0))).2 = g (t, z) := by
    change A.tube ((y (t, (z, 0))).1, (y (t, (z, 0))).2 + 0) = _
    rw [add_zero, Prod.eta]
    exact A.tube.right_inv hz.1
  have hModel₀ : J (ℝ × (Euc 1 × Euc r)) = J₀ := by
    rw [show J (ℝ × (Euc 1 × Euc r)) = (J ℝ).prod (J (Euc 1 × Euc r)) from modelWithCornersSelf_prod,
      show J (Euc 1 × Euc r) = TubeModel r from modelWithCornersSelf_prod]
  have hModel₁ : J (ℝ × Euc (r + 1)) = J₁ := modelWithCornersSelf_prod
  have hBModel : (J ℝ).prod (J (Euc 1 × Euc r)) = J₀ := by
    rw [show J (Euc 1 × Euc r) = TubeModel r from modelWithCornersSelf_prod]
  let : IsManifold (J (Euc 1 × Euc r)) ∞ (Tube r) := by
    rw [show J (Euc 1 × Euc r) = TubeModel r from modelWithCornersSelf_prod]
    exact IsManifold.prod Circle (Euc r)
  have hLoc (z : Circle) : IsLocalDiffeomorphAt (J (ℝ × (Euc 1 × Euc r))) (J (ℝ × Euc (r + 1)))
      ∞ Φ (t₀, (z, 0)) := by
    rw [hModel₀, hModel₁]
    have hB' : ContMDiffOn ((J ℝ).prod (J (Euc 1 × Euc r))) ((J ℝ).prod (J (Euc 1 × Euc r))) ∞ B U₀ := by
      rw [hBModel]
      exact hB
    have hBLoc := isLocalDiffeomorphAt_timePreserving_of_fixed_slice B hU₀ hB' (hIn₀ z)
      (fun _ _ => rfl) (Eventually.of_forall hFixed)
    change IsLocalDiffeomorphAt ((J ℝ).prod (J (Euc 1 × Euc r))) ((J ℝ).prod (J (Euc 1 × Euc r)))
      ∞ B (t₀, (z, 0)) at hBLoc
    rw [hBModel] at hBLoc
    exact hBLoc.comp _ _ (T'.isLocalDiffeomorphAt _ _ _ (hIn z).2)
  have hΦ : ContMDiffOn J₀ J₁ ∞ Φ U :=
    T'.contMDiffOn_toFun.comp (hB.mono inter_subset_left) (fun _ h => h.2)
  let U' := U ∩ (fun z => (Φ z).2) ⁻¹' Sᶜ
  have hU' : IsOpen U' :=
    (contMDiff_snd.comp_contMDiffOn hΦ).continuousOn.isOpen_inter_preimage hU hS.isOpen_compl
  have hIn' (z : Circle) : (t₀, (z, 0)) ∈ U' := by
    refine ⟨hIn z, ?_⟩
    change (Φ (t₀, (z, 0))).2 ∉ S
    rw [hAtCore t₀ z (hIn z)]
    exact hAvoid z
  obtain ⟨ε, hε, R, hR, hMove⟩ := exists_ambientDiffeomorph_near_time_of_tubular_motion_fixing_closed Φ t₀ hU'
    (fun _ _ => rfl) (fun t z w hz hw he => hInj t ((hAtCore t z hz.1).symm.trans (he.trans (hAtCore t w hw.1))))
    hIn' hLoc hS (fun _ h => h.2)
  refine ⟨ε, hε, min R (A.radius / 2), lt_min hR (half_pos A.radius_pos),
    (min_le_right _ _).trans_lt (half_lt_self A.radius_pos), ?_⟩
  intro t ht
  obtain ⟨hDom, D, hD, hFix⟩ := hMove t ht
  refine ⟨fun z => (hDom z).1.1, D, (fun z v hv => ?_), hFix⟩
  have he := hD z v (hv.trans (min_le_left _ _))
  change D (T (B (t₀, (z, v)))).2 = (T (B (t, (z, v)))).2 at he
  rw [hFixed] at he
  exact he

/-- For nearby times, an ambient diffeomorphism moves the chosen
initial tube to its translated coordinates over the moving core. -/
theorem exists_ambientDiffeomorph_near_time_of_framed_core_isotopy
    (g : ℝ × Circle → M) (hg : ContMDiff ((J ℝ).prod (𝓡 1)) (J (Euc (r + 1))) ∞ g)
    (hInj : ∀ t : ℝ, Injective (fun z : Circle => g (t, z)))
    (t₀ : ℝ) (A : Framed (M := M) (r := r)) (hCore : ∀ z, A.core z = g (t₀, z)) :
    ∃ ε > 0, ∃ R > 0, R < A.radius ∧
      ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), (∀ z, g (t, z) ∈ A.tube.target) ∧ ∃ D : M ≃ₘ^∞⟮J (Euc (r + 1)), J (Euc (r + 1))⟯ M,
        ∀ z v, ‖v‖ ≤ R → D (A.tube (z, v)) =
          A.tube ((A.tube.symm (g (t, z))).1, (A.tube.symm (g (t, z))).2 + v) := by
  obtain ⟨ε, hε, R, hR, hLt, hMove⟩ := exists_ambientDiffeomorph_near_time_of_framed_core_isotopy_fixing_closed
    g hg hInj t₀ A hCore (S := ∅) isClosed_empty (fun _ => notMem_empty _)
  refine ⟨ε, hε, R, hR, hLt, fun t ht => ?_⟩
  obtain ⟨hDom, D, hD, _⟩ := hMove t ht
  exact ⟨hDom, D, hD⟩

end

end Uniruledness.AbelianCover
