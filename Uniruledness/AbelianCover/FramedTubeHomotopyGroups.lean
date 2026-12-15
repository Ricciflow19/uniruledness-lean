import Uniruledness.AbelianCover.FramedTubeRelativeAvoidance
import Uniruledness.AbelianCover.HomotopyGroupInducedMap
import Mathlib.Topology.Order.ProjIcc

/-! Removing a framed core of codimension greater than the cube
dimension preserves representatives of homotopy classes. It also
preserves their relations below one less than the codimension. -/

namespace Uniruledness.AbelianCover

open Function Metric Set
open scoped Topology unitInterval

noncomputable section

private def cubeEmbed (N : Type*) : C(N → I, N → ℝ) :=
  ⟨fun x i => (x i).val, continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)⟩

private def cubeRetract (N : Type*) : C(N → ℝ, N → I) :=
  ⟨fun x i => projIcc 0 1 zero_le_one (x i), continuous_pi fun _ => continuous_projIcc.comp (continuous_apply _)⟩

private theorem cubeRetract_leftInverse (N : Type*) : LeftInverse (cubeRetract N) (cubeEmbed N) := by
  intro x
  funext i
  exact projIcc_val zero_le_one (x i)

private theorem cube_boundary_isCompact (N : Type*) [Fintype N] : IsCompact (Cube.boundary N) := by
  have hEq : Cube.boundary N = ⋃ i : N, (fun x : N → I => x i) ⁻¹' ({0, 1} : Set I) := by
    ext x
    simp [Cube.boundary]
  rw [hEq]
  have hPair : IsClosed ({0, 1} : Set I) := by
    simpa only [singleton_union] using (isClosed_singleton (x := (0 : I))).union
      (isClosed_singleton (x := (1 : I)))
  exact (isClosed_iUnion_of_finite (fun i => hPair.preimage (continuous_apply i))).isCompact

variable {P V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [TopologicalSpace P] [TopologicalSpace W]
  {N : Type*} [Fintype N] [Nonempty N] [DecidableEq N]

private def positiveRadiusInclusion (ρ : W → ℝ) : C({w : W | 0 < ρ w}, W) :=
  ⟨Subtype.val, continuous_subtype_val⟩

variable (tube : OpenPartialHomeomorph (P × V) W)
  {b r : ℝ} (hb : 0 < b) (hbr : b < r) (hTube : tube.source = univ ×ˢ ball (0 : V) r)
  (ρ : W → ℝ) (hρ : Continuous ρ)
  (hRadius : ∀ p v, ‖v‖ ≤ b → ρ (tube (p, v)) = ‖v‖)
  (hBelow : ρ ⁻¹' Iio b = tube '' (univ ×ˢ ball (0 : V) b))

include tube hb hbr hTube hρ hRadius hBelow in
/-- The complement of a framed core surjects on homotopy groups in
degrees strictly below the codimension of the core. -/
theorem framedTube_radialPositive_homotopyGroup_surjective
    (x₀ : {w : W | 0 < ρ w}) (hDim : Fintype.card N < Module.finrank ℝ V) :
    Surjective (homotopyGroupInducedMap (N := N) (x := x₀) (positiveRadiusInclusion ρ) rfl) := by
  intro k
  obtain ⟨p, rfl⟩ := Quotient.exists_rep k
  have hRank : Module.finrank ℝ (N → ℝ) < Module.finrank ℝ V := by
    simpa [Module.finrank_pi_fintype] using hDim
  obtain ⟨g, ⟨H⟩⟩ := framedTube_exists_relative_push_off tube hb hbr hTube ρ hρ hRadius hBelow
    (cubeEmbed N) (cubeRetract N) (cubeRetract_leftInverse N) hRank
    (p : C(N → I, W)) (cube_boundary_isCompact N)
    (fun y hy => (GenLoop.boundary p y hy).symm ▸ x₀.property)
  let q : GenLoop N {w : W | 0 < ρ w} x₀ := ⟨g, fun y hy => Subtype.ext
    ((H.fst_eq_snd hy).symm.trans (GenLoop.boundary p y hy))⟩
  refine ⟨Quotient.mk'' q, ?_⟩
  rw [homotopyGroupInducedMap_mk]
  exact Quotient.sound ⟨H.symm⟩

include tube hb hbr hTube hρ hRadius hBelow in
/-- The complement of a framed core injects on homotopy groups when
the degree plus one is still below its codimension. -/
theorem framedTube_radialPositive_homotopyGroup_injective
    (x₀ : {w : W | 0 < ρ w}) (hDim : Fintype.card N + 1 < Module.finrank ℝ V) :
    Injective (homotopyGroupInducedMap (N := N) (x := x₀) (positiveRadiusInclusion ρ) rfl) := by
  intro s t h
  obtain ⟨p, rfl⟩ := Quotient.exists_rep s
  obtain ⟨q, rfl⟩ := Quotient.exists_rep t
  rw [homotopyGroupInducedMap_mk, homotopyGroupInducedMap_mk] at h
  obtain ⟨H⟩ := Quotient.exact h
  let embed : C(I × (N → I), ℝ × (N → ℝ)) :=
    ⟨fun z => (z.1.val, cubeEmbed N z.2), (continuous_subtype_val.comp continuous_fst).prodMk
      ((cubeEmbed N).continuous.comp continuous_snd)⟩
  let retract : C(ℝ × (N → ℝ), I × (N → I)) :=
    ⟨fun z => (projIcc 0 1 zero_le_one z.1, cubeRetract N z.2),
      (continuous_projIcc.comp continuous_fst).prodMk ((cubeRetract N).continuous.comp continuous_snd)⟩
  have hInv : LeftInverse retract embed := fun z =>
    Prod.ext (projIcc_val zero_le_one z.1) (cubeRetract_leftInverse N z.2)
  have hRank : Module.finrank ℝ (ℝ × (N → ℝ)) < Module.finrank ℝ V := by
    simpa [Module.finrank_prod, Module.finrank_pi_fintype, Nat.add_comm] using hDim
  let S := ({0, 1} : Set I) ×ˢ (univ : Set (N → I)) ∪
    (univ : Set I) ×ˢ Cube.boundary N
  have hS : IsCompact S :=
    ((isCompact_singleton (x := (1 : I))).insert 0 |>.prod isCompact_univ).union
      (isCompact_univ.prod (cube_boundary_isCompact N))
  have hSPos (z : I × (N → I)) (hz : z ∈ S) : 0 < ρ (H z) := by
    rcases z with ⟨t, y⟩
    rcases hz with ⟨ht, _⟩ | ⟨_, hy⟩
    · rcases (show t = 0 ∨ t = 1 by simpa only [mem_insert_iff, mem_singleton_iff] using ht) with h | h
      · rw [h, H.apply_zero]
        exact (p y).property
      · rw [h, H.apply_one]
        exact (q y).property
    · have hCur : H (t, y) = (p y).val := H.prop' t y hy
      exact hCur.symm ▸ (p y).property
  obtain ⟨g, ⟨K⟩⟩ := framedTube_exists_relative_push_off tube hb hbr hTube ρ hρ hRadius hBelow
    embed retract hInv hRank H.toHomotopy.toContinuousMap hS hSPos
  have hg (z : I × (N → I)) (hz : z ∈ S) : (g z).val = H z := (K.fst_eq_snd hz).symm
  apply Quotient.sound
  refine ⟨{ toFun := g
            continuous_toFun := g.continuous
            map_zero_left := fun y => ?_
            map_one_left := fun y => ?_
            prop' := fun t y hy => ?_ }⟩
  · apply Subtype.ext
    exact (hg (0, y) (Or.inl ⟨by simp, mem_univ _⟩)).trans (H.apply_zero y)
  · apply Subtype.ext
    exact (hg (1, y) (Or.inl ⟨by simp, mem_univ _⟩)).trans (H.apply_one y)
  · apply Subtype.ext
    exact (hg (t, y) (Or.inr ⟨mem_univ _, hy⟩)).trans (H.prop' t y hy)

end

end Uniruledness.AbelianCover
