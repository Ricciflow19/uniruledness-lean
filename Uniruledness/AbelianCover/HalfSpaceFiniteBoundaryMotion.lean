import Uniruledness.AbelianCover.HalfSpaceBoundaryMotionExtension

/-!
# Finite composition of inward boundary motions
-/

namespace Uniruledness.AbelianCover

open Function Filter Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))
private abbrev H (d : ℕ) := EuclideanHalfSpace (d + 1)
private abbrev I (d : ℕ) := 𝓡∂ (d + 1)

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (H d) M] [IsManifold (I d) ∞ M]

/-- Every local motion has nonnegative inward normal velocity. -/
theorem halfSpaceLocalBoundaryPush_extension (A : HalfSpaceBoundaryExtensionAtlas d M)
    (C : HalfSpaceLocalBoundaryPushData d M) (c : OpenPartialHomeomorph M (H d))
    (hc : c ∈ atlas (H d) M) (p : M) (hP : (I d).IsBoundaryPoint p) (hp : p ∈ c.source) :
    ∃ F : HalfSpaceBoundaryMotionExtension C.move c ((I d) (c p)),
      0 ≤ F.normalVelocity ∧ (0 < C.weight p → 0 < F.normalVelocity) := by
  by_cases hC : p ∈ C.chart.source
  · exact halfSpaceLocalBoundaryPush_active_extension A C c hc p hP hp hC
  · obtain ⟨F, hF⟩ := halfSpaceLocalBoundaryPush_inactive_extension C c p hp
      (fun h => hC (C.supportCore_subset_source h))
    refine ⟨F, hF.symm ▸ le_rfl, ?_⟩
    simp [HalfSpaceLocalBoundaryPushData.weight, hC]

namespace HalfSpaceBoundaryMotionExtension

variable {c : OpenPartialHomeomorph M (H d)} {w : E d}

/-- The identity is an inward motion with zero velocity. -/
def identity (hw : w ∈ (c.extend (I d)).target) :
    HalfSpaceBoundaryMotionExtension (fun _ x => x) c w where
  formula := Prod.snd
  smoothNear := Filter.Eventually.of_forall (fun _ => contDiff_snd.contDiffAt)
  zero_identity := fun _ => rfl
  agrees := by
    have hwT : (I d).symm w ∈ c.target := (c.extend_target (I := I d) ▸ hw).1
    have hS : ∀ᶠ q : ℝ × E d in 𝓝 ((0, w) : ℝ × E d), (I d).symm q.2 ∈ c.target :=
      ((I d).continuous_symm.comp continuous_snd).continuousAt.eventually
        (c.open_target.eventually_mem hwT)
    filter_upwards [hS.filter_mono (nhdsWithin_le_nhds : 𝓝[halfSpaceBoundaryMotionDomain d] ((0,w) : ℝ × E d) ≤ _),
      self_mem_nhdsWithin] with q hq hD
    exact ⟨c.map_target hq, by rw [c.right_inv hq, (I d).right_inv hD.2]⟩

@[simp] theorem identity_velocity (hw : w ∈ (c.extend (I d)).target) :
    (identity hw).normalVelocity = 0 := by
  change (fderiv ℝ (Prod.snd : ℝ × E d → E d) (0,w) (1,0)) 0 = 0
  have hDer : HasFDerivAt (Prod.snd : ℝ × E d → E d) (ContinuousLinearMap.snd ℝ ℝ (E d)) (0,w) :=
    (ContinuousLinearMap.snd ℝ ℝ (E d)).hasFDerivAt
  rw [hDer.fderiv]
  rfl

variable {m₁ m₂ : ℝ → M → M}

/-- The smooth local formula of a composition is obtained by applying
each time-dependent formula at the same nonnegative time. -/
def comp (F₂ : HalfSpaceBoundaryMotionExtension m₂ c w)
    (F₁ : HalfSpaceBoundaryMotionExtension m₁ c w) :
    HalfSpaceBoundaryMotionExtension (fun t x => m₂ t (m₁ t x)) c w := by
  let Q (q : ℝ × E d) := (q.1, F₁.formula q)
  have hQ0 : Q (0,w) = (0,w) := Prod.ext rfl (F₁.zero_identity w)
  have hQnear : ∀ᶠ q in 𝓝 ((0,w) : ℝ × E d), ContDiffAt ℝ ∞ Q q := by
    filter_upwards [F₁.smoothNear] with q hq
    exact contDiff_fst.contDiffAt.prodMk hq
  have hQT : Tendsto Q (𝓝 ((0,w) : ℝ × E d)) (𝓝 ((0,w) : ℝ × E d)) :=
    by
      have hCont : ContinuousAt Q (0,w) := hQnear.self_of_nhds.continuousAt
      change Tendsto Q (𝓝 (0,w)) (𝓝 (Q (0,w))) at hCont
      rw [hQ0] at hCont
      exact hCont
  refine ⟨F₂.formula ∘ Q, ?_, ?_, ?_⟩
  · filter_upwards [hQnear, hQT.eventually F₂.smoothNear] with q hq hq'
    exact hq'.comp q hq
  · intro z
    change F₂.formula (0,F₁.formula (0,z)) = z
    rw [F₁.zero_identity, F₂.zero_identity]
  · have hQD : ∀ᶠ q in 𝓝[halfSpaceBoundaryMotionDomain d] ((0,w) : ℝ × E d),
        Q q ∈ halfSpaceBoundaryMotionDomain d := by
      filter_upwards [F₁.agrees, self_mem_nhdsWithin] with q hq hD
      exact ⟨hD.1, ⟨c (m₁ q.1 (c.symm ((I d).symm q.2))), hq.2⟩⟩
    have hQt : Tendsto Q (𝓝[halfSpaceBoundaryMotionDomain d] ((0,w) : ℝ × E d))
        (𝓝[halfSpaceBoundaryMotionDomain d] ((0,w) : ℝ × E d)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hQT.mono_left nhdsWithin_le_nhds, hQD⟩
    filter_upwards [F₁.agrees, hQt.eventually F₂.agrees] with q h₁ h₂
    have hBack : c.symm ((I d).symm (F₁.formula q)) = m₁ q.1 (c.symm ((I d).symm q.2)) := by
      rw [← h₁.2, (I d).left_inv, c.left_inv h₁.1]
    change m₂ q.1 (c.symm ((I d).symm (F₁.formula q))) ∈ c.source ∧
      (I d) (c (m₂ q.1 (c.symm ((I d).symm (F₁.formula q))))) = F₂.formula (Q q) at h₂
    rwa [hBack] at h₂

/-- On the time-zero slice the differential in the space directions
is exactly the identity. -/
theorem fderiv_space (F : HalfSpaceBoundaryMotionExtension m₁ c w) (v : E d) :
    fderiv ℝ F.formula (0,w) (0,v) = v := by
  let L : E d →L[ℝ] ℝ × E d := ContinuousLinearMap.inr ℝ ℝ (E d)
  have hL : HasFDerivAt (fun z : E d => ((0 : ℝ),z)) L w :=
    (hasFDerivAt_const (c := (0 : ℝ)) w).prodMk (hasFDerivAt_id w)
  have hDer := ((F.smoothNear.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp w hL)
  have hId : F.formula ∘ (fun z : E d => ((0 : ℝ),z)) = id := funext F.zero_identity
  change HasFDerivAt (F.formula ∘ fun z : E d => ((0 : ℝ),z)) _ w at hDer
  rw [hId] at hDer
  exact DFunLike.congr_fun (hDer.unique (hasFDerivAt_id w)) v

/-- The normal velocity of a composition is the sum of its normal
velocities, since its spatial differential at time zero is the identity. -/
theorem comp_velocity (F₂ : HalfSpaceBoundaryMotionExtension m₂ c w)
    (F₁ : HalfSpaceBoundaryMotionExtension m₁ c w) :
    (F₂.comp F₁).normalVelocity = F₂.normalVelocity + F₁.normalVelocity := by
  let Q (q : ℝ × E d) := (q.1,F₁.formula q)
  have hQ0 : Q (0,w) = (0,w) := Prod.ext rfl (F₁.zero_identity w)
  have hD₁ := (F₁.smoothNear.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hDQ : HasFDerivAt Q ((ContinuousLinearMap.fst ℝ ℝ (E d)).prod (fderiv ℝ F₁.formula (0,w))) (0,w) :=
    (ContinuousLinearMap.fst ℝ ℝ (E d)).hasFDerivAt.prodMk hD₁
  have hD₂ := (F₂.smoothNear.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  rw [← hQ0] at hD₂
  have hComp := hD₂.comp (0,w) hDQ
  change (fderiv ℝ (F₂.formula ∘ Q) (0,w) (1,0)) 0 = _
  rw [hComp.fderiv]
  change (fderiv ℝ F₂.formula (Q (0,w)) (1,fderiv ℝ F₁.formula (0,w) (1,0))) 0 = _
  rw [hQ0]
  let v := fderiv ℝ F₁.formula (0,w) (1,0)
  change (fderiv ℝ F₂.formula (0,w) (1,v)) 0 = _
  rw [show ((1,v) : ℝ × E d) = (1,0) + (0,v) from by simp, map_add, F₂.fderiv_space]
  rfl

end HalfSpaceBoundaryMotionExtension

/-- Apply a finite family of supported chart motions at a common time. -/
def halfSpaceFiniteBoundaryMotion : List (HalfSpaceLocalBoundaryPushData d M) → ℝ → M → M
  | [], _, x => x
  | C :: Cs, t, x => C.move t (halfSpaceFiniteBoundaryMotion Cs t x)

@[simp] theorem halfSpaceFiniteBoundaryMotion_zero (Cs : List (HalfSpaceLocalBoundaryPushData d M))
    (x : M) : halfSpaceFiniteBoundaryMotion Cs 0 x = x := by
  induction Cs with
  | nil => rfl
  | cons C Cs ih => simp [halfSpaceFiniteBoundaryMotion, ih]

/-- Positive velocity at a covered boundary point is preserved by all
the other chart motions. -/
theorem halfSpaceFiniteBoundaryMotion_extension (A : HalfSpaceBoundaryExtensionAtlas d M)
    (Cs : List (HalfSpaceLocalBoundaryPushData d M)) (c : OpenPartialHomeomorph M (H d))
    (hc : c ∈ atlas (H d) M) (p : M) (hP : (I d).IsBoundaryPoint p) (hp : p ∈ c.source) :
    ∃ F : HalfSpaceBoundaryMotionExtension (halfSpaceFiniteBoundaryMotion Cs) c ((I d) (c p)),
      0 ≤ F.normalVelocity ∧ ((∃ C ∈ Cs, 0 < C.weight p) → 0 < F.normalVelocity) := by
  induction Cs with
  | nil =>
    have hW : (I d) (c p) ∈ (c.extend (I d)).target :=
      (c.extend (I d)).map_source ((OpenPartialHomeomorph.extend_source c (I := I d)).symm ▸ hp)
    have hNonneg : 0 ≤ (HalfSpaceBoundaryMotionExtension.identity hW).normalVelocity := by
      rw [HalfSpaceBoundaryMotionExtension.identity_velocity]
    exact ⟨HalfSpaceBoundaryMotionExtension.identity hW, hNonneg, by simp⟩
  | cons C Cs ih =>
    obtain ⟨F₁,h₁,h₁'⟩ := ih
    obtain ⟨F₂,h₂,h₂'⟩ := halfSpaceLocalBoundaryPush_extension A C c hc p hP hp
    refine ⟨F₂.comp F₁, ?_, ?_⟩
    · change 0 ≤ (F₂.comp F₁).normalVelocity
      rw [HalfSpaceBoundaryMotionExtension.comp_velocity]
      exact add_nonneg h₂ h₁
    · intro hPos
      change 0 < (F₂.comp F₁).normalVelocity
      rw [HalfSpaceBoundaryMotionExtension.comp_velocity]
      obtain ⟨B,hB,hpos⟩ := hPos
      rcases List.mem_cons.mp hB with rfl | hB
      · exact add_pos_of_pos_of_nonneg (h₂' hpos) h₁
      · exact add_pos_of_nonneg_of_pos h₂ (h₁' ⟨B,hB,hpos⟩)

/-- Compactness of the actual boundary supplies a finite collection
of strictly inward motions covering the entire boundary. -/
theorem exists_halfSpaceFiniteBoundaryMotion [CompactSpace M] :
    ∃ Cs : List (HalfSpaceLocalBoundaryPushData d M),
      ∀ p : (I d).boundary M, ∃ C ∈ Cs, 0 < C.weight p.val := by
  classical
  choose C hC using fun p : (I d).boundary M => exists_halfSpaceLocalBoundaryPushData p
  let U (p : (I d).boundary M) : Set M := {x | 0 < (C p).weight x}
  have ho (p : (I d).boundary M) : IsOpen (U p) := (C p).weight_positive_isOpen
  have hcover : (I d).boundary M ⊆ ⋃ p, U p := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hC ⟨x,hx⟩⟩
  obtain ⟨s,hs⟩ := ((I d).isClosed_boundary (M := M) (n := ∞) (by simp)).isCompact.elim_finite_subcover U ho hcover
  refine ⟨s.toList.map C, fun p => ?_⟩
  obtain ⟨q,hq,hx⟩ := mem_iUnion₂.mp (hs p.property)
  exact ⟨C q, List.mem_map.mpr ⟨q,Finset.mem_toList.mpr hq,rfl⟩,hx⟩

end

end Uniruledness.AbelianCover
