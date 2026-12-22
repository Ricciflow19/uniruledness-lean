import Uniruledness.AbelianCover.SupportedFramedCircleTubeDiffeomorphism

/-! Disjoint local changes of normal radius are realized by a single
ambient diffeomorphism preserving every marked geometric core. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (d : ℕ) := 𝓘(ℝ, Euc d)

variable {M ι : Type} [Finite ι] [TopologicalSpace M] [T2Space M]
  {n d : ℕ} [ChartedSpace (Euc n) M]

/-- Ambient diffeomorphisms with disjoint supports may be composed
while retaining each prescribed diffeomorphism on its own open set. -/
theorem exists_diffeomorph_of_disjoint_supported_family
    (U : ι → Set M) (hDisj : Pairwise (Disjoint on U))
    (D : ι → M ≃ₘ^∞⟮J n, J n⟯ M)
    (hMap : ∀ i, MapsTo (D i) (U i) (U i))
    (hFix : ∀ i, EqOn (D i) id (U i)ᶜ) :
    ∃ C : M ≃ₘ^∞⟮J n, J n⟯ M, (∀ i, EqOn C (D i) (U i)) ∧
      EqOn C id (⋃ i, U i)ᶜ := by
  classical
  let := Fintype.ofFinite ι
  have hFin (s : Finset ι) :
      ∃ C : M ≃ₘ^∞⟮J n, J n⟯ M, (∀ i ∈ s, EqOn C (D i) (U i)) ∧
        ∀ x, (∀ i ∈ s, x ∉ U i) → C x = x := by
    induction s using Finset.induction_on with
    | empty => exact ⟨Diffeomorph.refl _ _ ∞, fun _ hi => (Finset.notMem_empty _ hi).elim, fun _ _ => rfl⟩
    | @insert i s hi hs =>
      obtain ⟨C, hAgree, hOutside⟩ := hs
      refine ⟨C.trans (D i), ?_, ?_⟩
      · intro j hj x hx
        rcases Finset.mem_insert.mp hj with he | hj
        · subst j
          have hC := hOutside x (fun k hk h => disjoint_left.mp (hDisj (show i ≠ k from fun he => hi (he.symm ▸ hk))) hx h)
          change D i (C x) = D i x
          rw [hC]
        · have hC := hAgree j hj hx
          have hKeep : D j x ∈ U j := hMap j hx
          have hAvoid : D j x ∉ U i :=
            fun h => disjoint_left.mp (hDisj (show j ≠ i from fun he => hi (he ▸ hj))) hKeep h
          change D i (C x) = D j x
          rw [hC, hFix i hAvoid]
          rfl
      · intro x hx
        have hCI := hOutside x (fun j hj => hx j (Finset.mem_insert_of_mem hj))
        change D i (C x) = x
        rw [hCI]
        exact hFix i (hx i (Finset.mem_insert_self _ _))
  obtain ⟨C, hAgree, hOutside⟩ := hFin Finset.univ
  exact ⟨C, fun i => hAgree i (Finset.mem_univ i), fun x hx =>
    hOutside x (fun i _ hi => hx (mem_iUnion.mpr ⟨i, hi⟩))⟩

set_option maxHeartbeats 6500000 in
/-- Contract the same inner radial range in every disjoint frame by
a common positive factor, without changing the rest of the manifold. -/
theorem exists_framedCircleFamily_contraction
    (A : ι → FramedInteriorCircleTube (J n) M d)
    (hDisj : Pairwise (fun i j => Disjoint (A i).tube.target (A j).tube.target))
    {b κ : ℝ} (hb : 0 < b) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hRad : ∀ i, b < (A i).radius) :
    ∃ D : M ≃ₘ^∞⟮J n, J n⟯ M,
      (∀ i p v, ‖v‖ ≤ b → D ((A i).tube (p, v)) = (A i).tube (p, κ • v)) ∧
      (∀ i, MapsTo D (A i).tube.target (A i).tube.target) ∧
      EqOn D id (⋃ i, (A i).tube.target)ᶜ := by
  classical
  have hLocal (i : ι) : ∃ D : M ≃ₘ^∞⟮J n, J n⟯ M,
      (∀ p v, ‖v‖ ≤ b → D ((A i).tube (p, v)) = (A i).tube (p, κ • v)) ∧
      MapsTo D (A i).tube.target (A i).tube.target ∧ EqOn D id ((A i).tube.target)ᶜ := by
    let R := (b + (A i).radius) / 2
    have hbR : b < R := by dsimp [R]; linarith [hRad i]
    have hR : R < (A i).radius := by dsimp [R]; linarith [hRad i]
    obtain ⟨φ, F, hMono, hZero, _, hOuter, hF₀, hRay, hInner, hFix⟩ :=
      exists_supported_radial_contraction (V := Euc d) hb hbR hκ hκ₁
    have hPos (s : ℝ) (hs : 0 < s) : 0 < φ s := hZero ▸ hMono hs
    have hIm := radialDiffeomorph_image_ball F φ hPos (hMono.strictMonoOn _) hF₀ hRay (A i).radius_pos
    rw [hOuter _ hR.le] at hIm
    obtain ⟨D, hD, hDfix⟩ := exists_supported_framedCircleTube_diffeomorph (A i) F hIm hR hFix
    refine ⟨D, fun p v hv => (hD p v (hv.trans_lt (hRad i))).trans (congrArg (fun w => (A i).tube (p, w)) (hInner v hv)), ?_, ?_⟩
    · intro x hx
      let z := (A i).tube.symm x
      have hZ : z ∈ (A i).tube.source := (A i).tube.map_target hx
      have hv : ‖z.2‖ < (A i).radius := mem_ball_zero_iff.mp (((A i).tube_source ▸ hZ).2)
      have hSrc : (z.1, F z.2) ∈ (A i).tube.source := (A i).tube_source.symm ▸
        ⟨mem_univ _, hIm ▸ mem_image_of_mem F (mem_ball_zero_iff.mpr hv)⟩
      have hx' : (A i).tube z = x := (A i).tube.right_inv hx
      have hD' : D ((A i).tube z) = (A i).tube (z.1, F z.2) := hD z.1 z.2 hv
      rw [← hx', hD']
      exact (A i).tube.map_source hSrc
    · intro x hx
      apply hDfix
      rintro ⟨z, hz, rfl⟩
      exact hx ((A i).tube.map_source ((A i).tube_source.symm ▸
        ⟨hz.1, closedBall_subset_ball hR hz.2⟩))
  choose D hD hMap hFix using hLocal
  obtain ⟨C, hC, hCfix⟩ := exists_diffeomorph_of_disjoint_supported_family
    (fun i => (A i).tube.target) hDisj D hMap hFix
  refine ⟨C, ?_, ?_, hCfix⟩
  · intro i p v hv
    have hz : (p, v) ∈ (A i).tube.source := (A i).tube_source.symm ▸
      ⟨mem_univ _, mem_ball_zero_iff.mpr (hv.trans_lt (hRad i))⟩
    exact (hC i ((A i).tube.map_source hz)).trans (hD i p v hv)
  · intro i x hx
    rw [hC i hx]
    exact hMap i hx

end

end Uniruledness.AbelianCover
