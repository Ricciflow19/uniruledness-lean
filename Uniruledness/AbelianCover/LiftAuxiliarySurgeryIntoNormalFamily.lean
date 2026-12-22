import Uniruledness.AbelianCover.ComposeAdditionalFramedCircleSurgery
import Uniruledness.AbelianCover.GeometricDistinguishedRelatorReplacement
import Uniruledness.AbelianCover.AmbientAlignmentOfArbitraryHomotopicFramedCores
import Uniruledness.AbelianCover.RestrictFramedCircleSurgeryCaps

/-! Transfer an auxiliary surgery from a simply connected upper mark
into the exterior of the original attaching family, and reassemble
all of the actual framed surgeries at common cutoffs. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (n : ℕ) := 𝓘(ℝ, Euc (n + 2))

variable {M W Y ι : Type} [Finite ι] [DecidableEq ι] [Nonempty ι]
  [TopologicalSpace ι] [DiscreteTopology ι]
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [PathConnectedSpace M] [LocallyPathConnectedSpace M]
  [TopologicalSpace W] [T2Space W] [CompactSpace W] [SimplyConnectedSpace W] [TopologicalSpace Y]
  {n : ℕ} [ChartedSpace (Euc (n + 2)) M] [IsManifold (J n) ∞ M]
  [ChartedSpace (Euc (n + 2)) W] [IsManifold (J n) ∞ W] [ChartedSpace (Euc (n + 2)) Y]

set_option maxHeartbeats 24000000 in
set_option synthInstance.maxHeartbeats 700000 in
/-- An auxiliary framed circle surgery on the simply connected upper
mark of a retained family may be lifted to a disjoint framed
representative on the original lower mark. The retained core maps
and framing germs stay fixed, and the augmented exact family cover
has the same final manifold as the upper auxiliary surgery. -/
theorem exists_lifted_auxiliary_framedCircle_family_surgery
    (hn : 3 ≤ n) (q₀ : sphere (0 : Euc (n + 1)) 1)
    (hMOrient : PositiveJacobianAtlas (J n) M) (hWOrient : PositiveJacobianAtlas (J n) W)
    (A : ι → FramedInteriorCircleTube (J n) M (n + 1))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hRad : ∀ i, b < (A i).radius)
    (hDisj : Pairwise (fun i j => Disjoint (A i).tube.target (A j).tube.target))
    (ρ : ι → M → ℝ) (hρ : ∀ i, Continuous (ρ i))
    (hRadius : ∀ i p v, ‖v‖ ≤ b → ρ i ((A i).tube (p, v)) = ‖v‖)
    (hBelow : ∀ i s, s ≤ b → ρ i ⁻¹' Iio s = (A i).tube '' (univ ×ˢ ball (0 : Euc (n + 1)) s))
    (hOff : ∀ i, EqOn (ρ i) (fun _ => b) (A i).tube.targetᶜ)
    (S : FramedCircleFamilySurgeryCover A a b (circleFamilySurgeryExterior a hρ) W)
    (T : FramedInteriorCircleTube (J n) W (n + 1))
    {c d : ℝ} (hc : 0 < c) (hcd : c < d) (hd : d < T.radius)
    (τ : W → ℝ) (hτ : Continuous τ)
    (hRT : ∀ p v, ‖v‖ ≤ d → τ (T.tube (p, v)) = ‖v‖)
    (hBT : τ ⁻¹' Iio d = T.tube '' (univ ×ˢ ball (0 : Euc (n + 1)) d))
    (Saux : FramedCircleFamilySurgeryCover (fun _ : Unit => T) c d
      (circleFamilySurgeryExterior c (fun _ : Unit => hτ)) Y)
    (o : M) :
    ∃ (A' : ι → FramedInteriorCircleTube (J n) M (n + 1))
      (B : FramedInteriorCircleTube (J n) M (n + 1)) (r s : ℝ),
      (∀ i, (A' i).core = (A i).core ∧ (A' i).tube.target ⊆ (A i).tube.target ∧
        ((A' i).tube : Circle × Euc (n + 1) → M) = (A i).tube) ∧
      (∃ p : Path o (B.core 1), transportedLoop p (fundamentalCircleLoop.map B.core.continuous) = 1) ∧
      0 < r ∧ r < s ∧ (∀ i, s < (A' i).radius) ∧ s < B.radius ∧
      Pairwise (fun i j => Disjoint (A' i).tube.target (A' j).tube.target) ∧
      (∀ i, Disjoint (A' i).tube.target B.tube.target) ∧
      ∃ (ρ' : ι → M → ℝ) (hρ' : ∀ i, Continuous (ρ' i)) (τ' : M → ℝ) (hτ' : Continuous τ'),
        (∀ i p v, ‖v‖ ≤ s → ρ' i ((A' i).tube (p, v)) = ‖v‖) ∧
        (∀ p v, ‖v‖ ≤ s → τ' (B.tube (p, v)) = ‖v‖) ∧
        (∀ i u, u ≤ s → ρ' i ⁻¹' Iio u = (A' i).tube '' (univ ×ˢ ball (0 : Euc (n + 1)) u)) ∧
        (∀ u ≤ s, τ' ⁻¹' Iio u = B.tube '' (univ ×ˢ ball (0 : Euc (n + 1)) u)) ∧
        (∀ i, EqOn (ρ' i) (fun _ => s) (A' i).tube.targetᶜ) ∧
        EqOn τ' (fun _ => s) B.tube.targetᶜ ∧
        let AF (j : Option ι) := j.elim B A'
        let hρF (j : Option ι) : Continuous (j.elim τ' ρ') := by
          cases j with
          | none => exact hτ'
          | some i => exact hρ' i
        Nonempty (FramedCircleFamilySurgeryCover AF r s (circleFamilySurgeryExterior r hρF) Y) := by
  classical
  obtain ⟨C, p, hp, A', hGerm, hDisj', hAvoid⟩ :=
    exists_framed_circle_representing_class_avoiding_finite_link (by omega : 4 < n + 1 + 1) hMOrient o 1 A hDisj
  obtain ⟨t, ht, htA⟩ := exists_common_positive_bound_of_finite (fun i => (A' i).radius) (fun i => (A' i).radius_pos)
  have hb := ha.trans hab
  let κ := min 1 (t / b)
  have hκ : 0 < κ := lt_min zero_lt_one (div_pos ht hb)
  have hκ₁ : κ ≤ 1 := min_le_left _ _
  have hκb (i : ι) : κ * b < (A' i).radius := by
    calc
      κ * b ≤ (t / b) * b := mul_le_mul_of_nonneg_right (min_le_right _ _) hb.le
      _ = t := div_mul_cancel₀ _ hb.ne'
      _ < (A' i).radius := htA i
  obtain ⟨ρ₀, hρ₀, hR₀, hB₀, hO₀, S₀, _, _, _, _⟩ :=
    exists_shrunk_framedCircleFamilySurgeryCover A A' ha hab hκ hκ₁ hDisj hRad hκb
      (fun i p v _ => congrFun (hGerm i).2.2.2 (p, v)) ρ hρ hRadius (fun i => hBelow i b le_rfl) S
  let a₀ := κ * a
  let b₀ := κ * b
  have ha₀ := mul_pos hκ ha
  have ha₀b₀ := mul_lt_mul_of_pos_left hab hκ
  have hb₀ := ha₀.trans ha₀b₀
  have hd₀ := hc.trans hcd
  let V := circleFamilySurgeryExterior a₀ hρ₀
  have hKeepC : C.tube.target ⊆ V := by
    intro x hx i
    change a₀ < ρ₀ i x
    rw [hO₀ i (fun h => disjoint_left.mp (hAvoid i) hx h)]
    exact ha₀b₀
  have hEmb : IsOpenEmbedding S₀.exterior := (isOpenEmbedding_iff_continuous_injective_isOpenMap).mpr
    ⟨S₀.exterior_local.contMDiff.continuous, S₀.exterior_injective, S₀.exterior_local.isOpenMap⟩
  obtain ⟨Q, _, hCoreQ, _, _⟩ :=
    exists_transferred_framed_interior_circle_tube_with_coordinates C V hKeepC S₀.exterior S₀.exterior_local hEmb
  have hHom : T.core.Homotopic Q.core := by
    let p := Path.refl (T.core 1)
    let q := PathConnectedSpace.somePath (T.core 1) (Q.core 1)
    exact circle_homotopic_of_equal_transported_classes p q (Subsingleton.elim _ _)
  obtain ⟨H, hH⟩ := exists_ambientDiffeomorph_of_arbitrary_homotopic_framed_cores
    (by omega : 4 < n + 1 + 1) hWOrient T Q q₀ hHom
  let F := T.map_to_diffeomorph H
  have hFC : F.core = Q.core := ContinuousMap.ext hH
  have hFCoord (z : Circle × Euc (n + 1)) : H.symm (F.tube z) = T.tube z := H.symm_apply_apply _
  let σ := τ ∘ H.symm
  have hσ : Continuous σ := hτ.comp H.symm.continuous
  have hRF (p : Circle) (v : Euc (n + 1)) (hv : ‖v‖ ≤ d) : σ (F.tube (p, v)) = ‖v‖ :=
    (congrArg τ (hFCoord (p, v))).trans (hRT p v hv)
  have hBF : σ ⁻¹' Iio d = F.tube '' (univ ×ˢ ball (0 : Euc (n + 1)) d) := by
    ext y
    constructor
    · intro hy
      obtain ⟨z, hz, he⟩ := hBT ▸ (show H.symm y ∈ τ ⁻¹' Iio d from hy)
      exact ⟨z, hz, H.symm.injective ((hFCoord z).trans he)⟩
    · rintro ⟨z, hz, rfl⟩
      change τ (H.symm (F.tube z)) < d
      rw [hFCoord]
      exact show T.tube z ∈ τ ⁻¹' Iio d from hBT.symm ▸ mem_image_of_mem T.tube hz
  obtain ⟨SF, _, _⟩ := exists_mapped_framed_circle_family_surgery_cover
    (fun _ : Unit => T) (fun _ : Unit => F) H.symm (Diffeomorph.refl (J n) Y ∞)
    (fun _ => hFCoord) (circleFamilySurgeryExterior c (fun _ : Unit => hτ))
    (circleFamilySurgeryExterior c (fun _ : Unit => hσ)) (fun _ => Iff.rfl) Saux
  let G : Opens M := ⟨C.tube.target, C.tube.open_target⟩
  let inc (z : G) : V := ⟨z.val, hKeepC z.property⟩
  let j : G → W := S₀.exterior ∘ inc
  have hInc : IsLocalDiffeomorph (J n) (J n) ∞ inc :=
    isLocalDiffeomorph_to_opens (isLocalDiffeomorph_opensInclusion (I := J n) G) V (fun z => (inc z).property)
  have hj : IsLocalDiffeomorph (J n) (J n) ∞ j :=
    fun z => (hInc z).comp _ _ (S₀.exterior_local (inc z))
  have hJEmb : IsOpenEmbedding j := (isOpenEmbedding_iff_continuous_injective_isOpenMap).mpr
    ⟨hj.contMDiff.continuous, S₀.exterior_injective.comp
      (fun _ _ h => Subtype.ext (congrArg (Subtype.val : V → M) h)), hj.isOpenMap⟩
  have hCoreIn (p : Circle) : C.core p ∈ C.tube.target := by
    rw [← C.tube_core]
    exact C.tube.map_source (C.tube_source.symm ▸ ⟨mem_univ _, mem_ball_self C.radius_pos⟩)
  let g : C(Circle, G) := ⟨fun p => ⟨C.core p, hCoreIn p⟩, C.core.continuous.subtype_mk _⟩
  have hFCore (p : Circle) : F.core p = j (g p) := by
    rw [hFC]
    obtain ⟨x, hx, he⟩ := hCoreQ p
    exact he.trans (congrArg S₀.exterior (Subtype.ext hx))
  obtain ⟨F', B, _, _, hFGerm, hBR, hBTarget, hBCore, hLift⟩ :=
    exists_framedCircleTube_lift_through_open_exterior G j hj hJEmb F g hFCore
  let μ := min a₀ (min c (B.radius * c / (2 * d)))
  have hμ : 0 < μ := lt_min ha₀ (lt_min hc (div_pos (mul_pos B.radius_pos hc) (mul_pos zero_lt_two hd₀)))
  let k₁ := μ / a₀
  have hk₁ : 0 < k₁ := div_pos hμ ha₀
  have hk₁₁ : k₁ ≤ 1 := (div_le_one ha₀).mpr (min_le_left _ _)
  let r := k₁ * a₀
  have hr : 0 < r := mul_pos hk₁ ha₀
  have hrμ : r = μ := div_mul_cancel₀ _ ha₀.ne'
  let k₂ := r / c
  have hk₂ : 0 < k₂ := div_pos hr hc
  have hk₂₁ : k₂ ≤ 1 := (div_le_one hc).mpr (hrμ.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hk₂c : k₂ * c = r := div_mul_cancel₀ _ hc.ne'
  let s₁ := k₁ * b₀
  let s₂ := k₂ * d
  let s := min s₁ s₂
  have hrs₁ : r < s₁ := mul_lt_mul_of_pos_left ha₀b₀ hk₁
  have hrs₂ : r < s₂ := hk₂c ▸ mul_lt_mul_of_pos_left hcd hk₂
  have hrs : r < s := lt_min hrs₁ hrs₂
  have hs₂B : s₂ < B.radius := by
    have h : r ≤ B.radius * c / (2 * d) := hrμ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    calc
      s₂ ≤ (B.radius * c / (2 * d) / c) * d := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right h hc.le) hd₀.le
      _ = B.radius / 2 := by field_simp
      _ < B.radius := half_lt_self B.radius_pos
  have hs₁A (i : ι) : s₁ < (A' i).radius :=
    (mul_le_of_le_one_left hb₀.le hk₁₁).trans_lt (hκb i)
  obtain ⟨ρ₁, hρ₁, hR₁, hB₁, hO₁, S₁, D, hD, hExt₁, _⟩ :=
    exists_shrunk_framedCircleFamilySurgeryCover A' A' ha₀ ha₀b₀ hk₁ hk₁₁ hDisj' hκb hs₁A
      (fun _ _ _ _ => rfl) ρ₀ hρ₀ hR₀ (fun i => hB₀ i _ le_rfl) S₀
  obtain ⟨ρ₂, hρ₂, hR₂, hB₂, hO₂, S₂, _, hExt₂⟩ := S₁.exists_restricted_caps
    hr hrs (min_le_left _ _) hDisj' hs₁A hR₁ hB₁ hO₁
  obtain ⟨σ₁, hσ₁, hRS₁, hBS₁, hOS₁, SF₁, _, _, _, _⟩ :=
    exists_shrunk_framedCircleFamilySurgeryCover (fun _ : Unit => F) (fun _ : Unit => F') hc hcd hk₂ hk₂₁
      (fun _ _ h => (h (Subsingleton.elim _ _)).elim) (fun _ => hd)
      (fun _ => hBR ▸ hs₂B) (fun _ p v _ => congrFun hFGerm (p, v))
      (fun _ => σ) (fun _ => hσ) (fun _ => hRF) (fun _ => hBF) SF
  have SF₁' : FramedCircleFamilySurgeryCover (fun _ : Unit => F') r s₂
      (circleFamilySurgeryExterior r hσ₁) Y := hk₂c ▸ SF₁
  obtain ⟨σ₂, hσ₂, hRS₂, hBS₂, _, SF₂, _, _⟩ :=
    SF₁'.exists_restricted_caps hr hrs (min_le_right _ _)
      (fun _ _ h => (h (Subsingleton.elim _ _)).elim) (fun _ => hBR ▸ hs₂B) hRS₁ hBS₁ hOS₁
  let V₁ := circleFamilySurgeryExterior r hρ₁
  let V₂ := circleFamilySurgeryExterior r hρ₂
  have hBs : s < B.radius := (min_le_right _ _).trans_lt hs₂B
  obtain ⟨τ', hτ', hR', hB', hO'⟩ :=
    exists_framedTube_radial_cutoff_constant_outside B.tube B.tube_source hBs
  have hAvoidB (i : ι) : Disjoint (A' i).tube.target B.tube.target :=
    (hAvoid i).symm.mono_right hBTarget
  obtain ⟨B', τB, hBR', hτB, hLeft, hRight, hCoords, hRB', hBB', _, _, _⟩ :=
    S₂.exists_transferred_extra_tube_with_cutoff hr hrs (fun i => (min_le_left _ _).trans_lt (hs₁A i))
      hO₂ B hAvoidB hBs τ' hτ' hR' hB' hO'
  have hNorm (p : Circle) (v : Euc (n + 1)) (hv : ‖v‖ ≤ s) :
      B'.tube (p, v) = F'.tube (p, v) := by
    have hSrc : (p, v) ∈ B.tube.source := B.tube_source.symm ▸
      ⟨mem_univ _, mem_ball_zero_iff.mpr (hv.trans_lt hBs)⟩
    obtain ⟨x, hx, he⟩ := hLift (p, v) hSrc
    obtain ⟨z, hz, hB'⟩ := hCoords (p, v) hSrc
    have hFix : D x.val = x.val := hD (fun hh => by
      obtain ⟨i, hi⟩ := mem_iUnion.mp hh
      exact disjoint_left.mp (hAvoid i) x.property hi)
    have hKeep₁ : D x.val ∈ V₁ := by
      intro i
      change r < ρ₁ i (D x.val)
      rw [hFix, hO₁ i (fun hi => disjoint_left.mp (hAvoid i) x.property hi)]
      exact hrs₁
    let w : V₁ := ⟨D x.val, hKeep₁⟩
    have hExt₁' := hExt₁ (inc x) w rfl
    have hExt₂' := hExt₂ w z (show w.val = z.val from hFix.trans (hx.trans hz.symm))
    exact hB'.trans (hExt₂'.symm.trans (hExt₁'.trans he))
  obtain ⟨SB, _⟩ := SF₂.exists_of_same_framed_disks hr hrs (B := fun _ : Unit => B')
    (hσ := fun _ => hτB) (fun _ => hNorm) hRS₂ (fun _ => hRB')
    (fun u => hBS₂ u _ le_rfl) (fun _ => hBB' _ le_rfl)
  have hFinal := exists_composed_additional_framedCircle_surgery (by omega : 2 ≤ n) q₀ A' B hr hrs
    (fun i => (min_le_left _ _).trans_lt (hs₁A i)) hBs hDisj' hAvoidB
    ρ₂ hρ₂ τ' hτ' hR₂ hR' (fun i => hB₂ i s le_rfl) (hB' s le_rfl) hO₂ hO'
    S₂ B' τB hτB hLeft hRight hRB' hCoords SB
  have hCeq : B.core = C.core := ContinuousMap.ext hBCore
  refine ⟨A', B, r, s, fun i => ⟨(hGerm i).1, (hGerm i).2.2.1, (hGerm i).2.2.2⟩, ?_,
    hr, hrs, fun i => (min_le_left _ _).trans_lt (hs₁A i), hBs, hDisj', hAvoidB,
    ρ₂, hρ₂, τ', hτ', hR₂, hR', hB₂, hB', hO₂, hO', hFinal⟩
  rw [hCeq]
  exact ⟨p, hp⟩

end

end Uniruledness.AbelianCover
