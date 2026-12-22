import Uniruledness.AbelianCover.NormalizationCylinderHalfSpaceModels
import Uniruledness.AbelianCover.CompactSmoothRadialDivision
import Uniruledness.AbelianCover.NormedLocalDiffeomorph
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# A local inverse on the half-space from a smooth ordinary extension
-/

namespace Uniruledness.AbelianCover

open Set Filter Function Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev U (d : ℕ) := Fin d → ℝ
private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))
private abbrev H (d : ℕ) := EuclideanHalfSpace (d + 1)
private abbrev I (d : ℕ) := 𝓡∂ (d + 1)

set_option maxHeartbeats 10000000 in
/-- A smooth ordinary extension which preserves the boundary and
has strictly inward normal derivative preserves the sign of the
normal coordinate on a whole open neighborhood of that boundary point. -/
theorem halfSpaceExtension_eventually_preserves_sign {d : ℕ} (f : E d → E d) (z : U d)
    (hSmooth : ∀ᶠ w in 𝓝 (realHalfSpaceConsLinearEquiv d (0, z)), ContDiffAt ℝ ∞ f w)
    (hBoundary : ∀ᶠ y in 𝓝 z, f (realHalfSpaceConsLinearEquiv d (0, y)) 0 = 0)
    (hNormal : 0 < (fderiv ℝ f (realHalfSpaceConsLinearEquiv d (0, z))
      (realHalfSpaceConsLinearEquiv d (1, 0))) 0) :
    ∀ᶠ w in 𝓝 (realHalfSpaceConsLinearEquiv d (0, z)), (0 ≤ f w 0 ↔ 0 ≤ w 0) := by
  let L := realHalfSpaceConsLinearEquiv d
  let g (p : ℝ × U d) := f (L p) 0
  let p : ℝ × U d := (0, z)
  let pr : E d →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hG : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ g q := by
    filter_upwards [L.continuous.continuousAt.eventually hSmooth] with q hq
    exact pr.contDiff.contDiffAt.comp q (hq.comp q L.contDiff.contDiffAt)
  have hZero : ∀ᶠ y in 𝓝 z, g (0, y) = 0 := hBoundary
  have hD := (pr.hasFDerivAt.comp p
    ((hSmooth.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp p L.hasFDerivAt)).fderiv
  change fderiv ℝ g p = _ at hD
  have hPos : 0 < radialDivision g p := by
    rw [show p = (0, z) from rfl, radialDivision_zero]
    change 0 < fderiv ℝ g p (1, 0)
    rw [hD]
    exact hNormal
  have h := radialDivision_eventually_smooth_scalar g z hG hZero
  have hP : ∀ᶠ q in 𝓝 p, 0 < radialDivision g q := by
    have hMem : radialDivision g p ∈ Ioi (0 : ℝ) := hPos
    exact h.self_of_nhds.1.continuousAt.eventually (isOpen_Ioi.eventually_mem hMem)
  have hSign : ∀ᶠ q in 𝓝 p, (0 ≤ g q ↔ 0 ≤ q.1) := by
    filter_upwards [h, hP] with q hq hp
    rw [hq.2]
    change (0 ≤ q.1 * radialDivision g q ↔ 0 ≤ q.1)
    exact mul_nonneg_iff_of_pos_right hp
  have hInv : Tendsto L.symm (𝓝 (L p)) (𝓝 p) := by
    rw [← L.symm_apply_apply p]
    exact L.symm.continuous.continuousAt
  filter_upwards [hInv.eventually hSign] with w hw
  change (0 ≤ f (L (L.symm w)) 0 ↔ 0 ≤ (L.symm w).1) at hw
  rw [L.apply_symm_apply, realHalfSpaceConsLinearEquiv_symm_first] at hw
  exact hw

/-- Restrict a smooth ordinary inverse to the genuine half-space
where the forward map preserves the normal-coordinate sign. -/
def halfSpaceRestrictionOfOpenPartialHomeomorph {d : ℕ} (e : OpenPartialHomeomorph (E d) (E d))
    (hSign : ∀ w ∈ e.source, (0 ≤ e w 0 ↔ 0 ≤ w 0)) :
    OpenPartialHomeomorph (H d) (H d) := by
  classical
  let S : Set (H d) := Subtype.val ⁻¹' e.source
  let T : Set (H d) := Subtype.val ⁻¹' e.target
  let zero : H d := ⟨0, by simp⟩
  let f (x : H d) : H d := if hx : x ∈ S then ⟨e x.val, (hSign x.val hx).mpr x.property⟩ else zero
  let g (x : H d) : H d := if hx : x ∈ T then ⟨e.symm x.val, (hSign _ (e.map_target hx)).mp
    (show 0 ≤ e (e.symm x.val) 0 from by rw [e.right_inv hx]; exact x.property)⟩ else zero
  have hf (x : H d) (hx : x ∈ S) : (f x).val = e x.val := by simp only [f, dite_eq_left hx]
  have hg (x : H d) (hx : x ∈ T) : (g x).val = e.symm x.val := by simp only [g, dite_eq_left hx]
  have hF (x : H d) (hx : x ∈ S) : f x ∈ T := by
    change (f x).val ∈ e.target
    rw [hf x hx]
    exact e.map_source hx
  have hG (x : H d) (hx : x ∈ T) : g x ∈ S := by
    change (g x).val ∈ e.source
    rw [hg x hx]
    exact e.map_target hx
  refine
    { toFun := f
      invFun := g
      source := S
      target := T
      map_source' := hF
      map_target' := hG
      left_inv' := ?_
      right_inv' := ?_
      open_source := e.open_source.preimage continuous_subtype_val
      open_target := e.open_target.preimage continuous_subtype_val
      continuousOn_toFun := ?_
      continuousOn_invFun := ?_ }
  · intro x hx
    apply Subtype.ext
    rw [hg _ (hF x hx), hf x hx, e.left_inv hx]
  · intro x hx
    apply Subtype.ext
    rw [hf _ (hG x hx), hg x hx, e.right_inv hx]
  · apply Topology.IsEmbedding.subtypeVal.isInducing.continuousOn_iff.mpr
    exact (e.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hx => hx)).congr hf
  · apply Topology.IsEmbedding.subtypeVal.isInducing.continuousOn_iff.mpr
    exact (e.symm.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hx => hx)).congr hg

theorem halfSpaceRestrictionOfOpenPartialHomeomorph_source {d : ℕ} (e : OpenPartialHomeomorph (E d) (E d))
    (hs : ∀ w ∈ e.source, (0 ≤ e w 0 ↔ 0 ≤ w 0)) :
    (halfSpaceRestrictionOfOpenPartialHomeomorph e hs).source = Subtype.val ⁻¹' e.source := rfl

theorem halfSpaceRestrictionOfOpenPartialHomeomorph_target {d : ℕ} (e : OpenPartialHomeomorph (E d) (E d))
    (hs : ∀ w ∈ e.source, (0 ≤ e w 0 ↔ 0 ≤ w 0)) :
    (halfSpaceRestrictionOfOpenPartialHomeomorph e hs).target = Subtype.val ⁻¹' e.target := rfl

theorem halfSpaceRestrictionOfOpenPartialHomeomorph_apply {d : ℕ} (e : OpenPartialHomeomorph (E d) (E d))
    (hs : ∀ w ∈ e.source, (0 ≤ e w 0 ↔ 0 ≤ w 0))
    (x : H d) (hx : x ∈ (halfSpaceRestrictionOfOpenPartialHomeomorph e hs).source) :
    (halfSpaceRestrictionOfOpenPartialHomeomorph e hs x).val = e x.val := by
  classical
  change (if h : x.val ∈ e.source then (⟨e x.val, _⟩ : H d) else ⟨0, by simp⟩).val = _
  have h : x.val ∈ e.source := hx
  simp only [dite_eq_left h]

theorem halfSpaceRestrictionOfOpenPartialHomeomorph_symm_apply {d : ℕ} (e : OpenPartialHomeomorph (E d) (E d))
    (hs : ∀ w ∈ e.source, (0 ≤ e w 0 ↔ 0 ≤ w 0))
    (x : H d) (hx : x ∈ (halfSpaceRestrictionOfOpenPartialHomeomorph e hs).target) :
    ((halfSpaceRestrictionOfOpenPartialHomeomorph e hs).symm x).val = e.symm x.val := by
  classical
  change (if h : x.val ∈ e.target then (⟨e.symm x.val, _⟩ : H d) else ⟨0, by simp⟩).val = _
  have h : x.val ∈ e.target := hx
  simp only [dite_eq_left h]

/-- Smoothness of a restricted ordinary map in the half-space
manifold structure. -/
theorem halfSpaceRestrictionOfOpenPartialHomeomorph_contMDiffOn {d : ℕ} (e : OpenPartialHomeomorph (E d) (E d))
    (hs : ∀ w ∈ e.source, (0 ≤ e w 0 ↔ 0 ≤ w 0))
    (h : ContDiffOn ℝ ∞ e e.source) :
    ContMDiffOn (I d) (I d) ∞ (halfSpaceRestrictionOfOpenPartialHomeomorph e hs)
      (halfSpaceRestrictionOfOpenPartialHomeomorph e hs).source := by
  let c := halfSpaceRestrictionOfOpenPartialHomeomorph e hs
  have hF : ContMDiffOn (I d) 𝓘(ℝ, E d) ∞ (fun x : H d => e x.val) c.source :=
    (contMDiffOn_iff_contDiffOn.mpr h).comp (I d).contMDiff.contMDiffOn (fun x hx => hx)
  have hEq : ContMDiffOn (I d) 𝓘(ℝ, E d) ∞ ((I d) ∘ c) c.source :=
    hF.congr (fun x hx => halfSpaceRestrictionOfOpenPartialHomeomorph_apply e hs x hx)
  have hG := (I d).contMDiffOn_symm.comp hEq (show MapsTo ((I d) ∘ c) c.source (range (I d)) from
    fun x _ => mem_range_self (c x))
  exact hG.congr (fun x _ => ((I d).left_inv (c x)).symm)

/-- Smoothness of the restricted inverse in the same half-space model. -/
theorem halfSpaceRestrictionOfOpenPartialHomeomorph_symm_contMDiffOn {d : ℕ} (e : OpenPartialHomeomorph (E d) (E d))
    (hs : ∀ w ∈ e.source, (0 ≤ e w 0 ↔ 0 ≤ w 0))
    (h : ContDiffOn ℝ ∞ e.symm e.target) :
    ContMDiffOn (I d) (I d) ∞ (halfSpaceRestrictionOfOpenPartialHomeomorph e hs).symm
      (halfSpaceRestrictionOfOpenPartialHomeomorph e hs).target := by
  let c := halfSpaceRestrictionOfOpenPartialHomeomorph e hs
  have hF : ContMDiffOn (I d) 𝓘(ℝ, E d) ∞ (fun x : H d => e.symm x.val) c.target :=
    (contMDiffOn_iff_contDiffOn.mpr h).comp (I d).contMDiff.contMDiffOn (fun x hx => hx)
  have hEq : ContMDiffOn (I d) 𝓘(ℝ, E d) ∞ ((I d) ∘ c.symm) c.target :=
    hF.congr (fun x hx => halfSpaceRestrictionOfOpenPartialHomeomorph_symm_apply e hs x hx)
  have hG := (I d).contMDiffOn_symm.comp hEq (show MapsTo ((I d) ∘ c.symm) c.target (range (I d)) from
    fun x _ => mem_range_self (c.symm x))
  exact hG.congr (fun x _ => ((I d).left_inv (c.symm x)).symm)

set_option maxHeartbeats 12000000 in
/-- The half-space inverse function theorem for an ordinary smooth
extension with invertible differential and positive normal derivative.
The chosen inverse chart may be restricted to any desired neighborhood
of the source point. -/
theorem exists_halfSpaceLocalDiffeomorph_of_smooth_extension {d : ℕ}
    (f : E d → E d) (z : U d) (D : E d ≃L[ℝ] E d) (R : Set (E d))
    (hR : R ∈ 𝓝 (realHalfSpaceConsLinearEquiv d (0, z)))
    (hSmooth : ∀ᶠ w in 𝓝 (realHalfSpaceConsLinearEquiv d (0, z)), ContDiffAt ℝ ∞ f w)
    (hDer : HasFDerivAt f (D : E d →L[ℝ] E d) (realHalfSpaceConsLinearEquiv d (0, z)))
    (hBoundary : ∀ᶠ y in 𝓝 z, f (realHalfSpaceConsLinearEquiv d (0, y)) 0 = 0)
    (hNormal : 0 < (D (realHalfSpaceConsLinearEquiv d (1, 0))) 0) :
    ∃ e : PartialDiffeomorph (I d) (I d) (H d) (H d) ∞,
      (⟨realHalfSpaceConsLinearEquiv d (0, z), le_rfl⟩ : H d) ∈ e.source ∧
      ∀ x ∈ e.source, x.val ∈ R ∧ (e x).val = f x.val := by
  let x := realHalfSpaceConsLinearEquiv d (0, z)
  have hN : 0 < fderiv ℝ f x (realHalfSpaceConsLinearEquiv d (1, 0)) 0 := by
    rw [hDer.fderiv]
    exact hNormal
  have hS := halfSpaceExtension_eventually_preserves_sign f z hSmooth hBoundary hN
  obtain ⟨e, he, hF, hSmoothE, hSmoothInv⟩ := exists_normed_openLocalDiffeomorph f x D hSmooth hDer
  have hNear : {w | (0 ≤ f w 0 ↔ 0 ≤ w 0)} ∩ R ∈ 𝓝 x := Filter.inter_mem hS hR
  obtain ⟨U, hU, hOpen, hxU⟩ := mem_nhds_iff.mp hNear
  let e' := e.restrOpen U hOpen
  have hSign : ∀ w ∈ e'.source, 0 ≤ e' w 0 ↔ 0 ≤ w 0 := by
    intro w hw
    change 0 ≤ e w 0 ↔ _
    rw [congrFun hF w]
    exact (hU hw.2).1
  have hE : ContDiffOn ℝ ∞ e' e'.source := hSmoothE.mono inter_subset_left
  have hEI : ContDiffOn ℝ ∞ e'.symm e'.target :=
    hSmoothInv.mono (fun y hy => hy.1)
  let c := halfSpaceRestrictionOfOpenPartialHomeomorph e' hSign
  let P : PartialDiffeomorph (I d) (I d) (H d) (H d) ∞ :=
    { toPartialEquiv := c.toPartialEquiv
      open_source := c.open_source
      open_target := c.open_target
      contMDiffOn_toFun := halfSpaceRestrictionOfOpenPartialHomeomorph_contMDiffOn e' hSign hE
      contMDiffOn_invFun := halfSpaceRestrictionOfOpenPartialHomeomorph_symm_contMDiffOn e' hSign hEI }
  refine ⟨P, ⟨he, hxU⟩, ?_⟩
  intro y hy
  have hy' : y.val ∈ e'.source := hy
  refine ⟨(hU hy'.2).2, ?_⟩
  change (c y).val = f y.val
  rw [halfSpaceRestrictionOfOpenPartialHomeomorph_apply e' hSign y hy]
  exact congrFun hF y.val


end

end Uniruledness.AbelianCover
