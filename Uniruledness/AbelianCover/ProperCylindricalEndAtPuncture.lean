import Uniruledness.AbelianCover.PuncturedBallCylindricalCoordinates
import Uniruledness.AbelianCover.CylindricalEndRestrictAmbient
import Uniruledness.AbelianCover.LocalDiffeomorphismOpenRange

/-! Removing the center of a small interior coordinate ball
produces a proper cylindrical end with round sphere cross-sections. -/

namespace Uniruledness.AbelianCover

open Function Metric Set TopologicalSpace Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev V (d : ℕ) := Fin d → ℝ
private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (d : ℕ) := 𝓘(ℝ, V d)
private abbrev R := 𝓘(ℝ, ℝ)
private abbrev Pos : Opens ℝ := ⟨Ioi 0, isOpen_Ioi⟩

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (V (d + 1)) M]
  [IsManifold (J (d + 1)) ∞ M] [T2Space M]

/-- The manifold with one point removed, as an open subset. -/
def puncturedManifoldOpen (p : M) : Opens M := ⟨{p}ᶜ, isOpen_compl_singleton⟩

set_option maxHeartbeats 6600000 in
/-- The puncture at the center of an interior chart has a
cylindrical end. The tails are preimages of coordinate balls. -/
theorem exists_properCylindricalEnd_at_puncture
    (c : OpenPartialHomeomorph M (Euc (d + 1)))
    (hc : ContMDiffOn (J (d + 1)) 𝓘(ℝ, Euc (d + 1)) ∞ c c.source)
    (hci : ContMDiffOn 𝓘(ℝ, Euc (d + 1)) (J (d + 1)) ∞ c.symm c.target)
    {p : M} (hp : p ∈ c.source) (h₀ : c p = 0)
    {r : ℝ} (hr : 0 < r) (hR : closedBall (0 : Euc (d + 1)) r ⊆ c.target) :
    ∃ C : ProperCylindricalEnd (d := d) (𝓡 d) (sphere (0 : Euc (d + 1)) 1) (puncturedManifoldOpen p),
      (C.region : Set (puncturedManifoldOpen p)) ⊆ Subtype.val ⁻¹' (c.symm '' ball 0 r) ∧
      ∀ t : ℝ, 0 < t →
        C.openTail t = Subtype.val ⁻¹' (c.symm '' ball 0 (r * Real.exp (-t))) := by
  let E := Euc (d + 1)
  let : Fact (Module.finrank ℝ E = d + 1) := ⟨by simp [E, Euc]⟩
  let S := sphere (0 : E) 1
  let p₀ : S := ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by
    change ‖PiLp.single (β := fun _ : Fin (d + 1) => ℝ) 2 0 1‖ = 1
    rw [PiLp.norm_single, norm_one])⟩
  let O : Opens E := puncturedBallOpen r
  let X := puncturedManifoldOpen p
  have hO : (O : Set E) ⊆ c.target := fun _ hx => hR (ball_subset_closedBall hx.1)
  have hLoc := isLocalDiffeomorph_openPartialHomeomorph_on_opens c.symm hci hc O hO
  have hInj : Injective (fun x : O => c.symm x.val) :=
    fun x y he => Subtype.ext (c.symm.injOn (hO x.property) (hO y.property) he)
  let B := hLoc.image
  let D := IsLocalDiffeomorph.diffeomorphToOpenRange hLoc hInj
  have hpInv : c.symm (0 : E) = p := h₀ ▸ c.left_inv hp
  have hBX : B ≤ X := by
    rintro _ ⟨y, rfl⟩ he
    have h := congrArg c (show c.symm y.val = p from he)
    rw [c.right_inv (hO y.property), h₀] at h
    exact y.property.2 h
  let B' := restrictAmbientOpen B X
  let P := puncturedBallCylindricalDiffeomorph (d := d) p₀ r hr
  let A : (S × Pos) ≃ₘ^∞⟮(𝓡 d).prod R, J (d + 1)⟯ B' :=
    P.trans (D.trans (restrictAmbientOpenDiffeomorph B X hBX))
  have hA (q : S × Pos) : (A q).val.val = c.symm (P q).val := rfl
  have hNorm (q : S × Pos) : ‖(P q).val‖ = r * Real.exp (-q.2.val) :=
    norm_puncturedBallCylindricalDiffeomorph (d := d) p₀ r hr q
  have hSet (T : Set E) (V' : Set ℝ) (hT : ∀ x ∈ T, ‖x‖ < r)
      (hTime : ∀ q : S × Pos, (P q).val ∈ T ↔ q.2.val ∈ V') :
      (Subtype.val '' {x : B' | (A.symm x).2.val ∈ V'} : Set X) = Subtype.val ⁻¹' (c.symm '' T) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      let q := A.symm z
      have hTq := (hTime q).mpr hz
      have he := hA q
      rw [A.apply_symm_apply] at he
      exact ⟨(P q).val, hTq, he.symm⟩
    · rintro ⟨y, hy, he⟩
      have hy₀ : y ≠ 0 := fun hz => x.property (by rw [hz, hpInv] at he; exact he.symm)
      let z : O := ⟨y, mem_ball_zero_iff.mpr (hT y hy), hy₀⟩
      let q := P.symm z
      have hEq : (P q).val = y := congrArg Subtype.val (P.apply_symm_apply z)
      have hq : q.2.val ∈ V' := (hTime q).mp (hEq.symm ▸ hy)
      have hx : (A q).val = x := Subtype.ext ((hA q).trans ((congrArg c.symm hEq).trans he))
      refine ⟨A q, ?_, hx⟩
      change (A.symm (A q)).2.val ∈ V'
      rw [A.symm_apply_apply]
      exact hq
  have hRad (t : ℝ) (ht : 0 < t) : r * Real.exp (-t) < r :=
    mul_lt_of_lt_one_right hr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))
  have hClosed (t : ℝ) (ht : 0 < t) :
      IsClosed (Subtype.val '' {x : B' | t ≤ (A.symm x).2.val} : Set X) := by
    let Rₜ := r * Real.exp (-t)
    have hRₜ : Rₜ < r := hRad t ht
    have hT : closedBall (0 : E) Rₜ ⊆ c.target := (closedBall_subset_closedBall hRₜ.le).trans hR
    have hC : IsCompact (c.symm '' closedBall (0 : E) Rₜ) :=
      (isCompact_closedBall _ _).image_of_continuousOn (c.continuousOn_symm.mono hT)
    have hEq := hSet (closedBall (0 : E) Rₜ) (Ici t)
      (fun x hx => (mem_closedBall_zero_iff.mp hx).trans_lt hRₜ)
      (fun q => by rw [mem_closedBall_zero_iff, hNorm, mul_le_mul_iff_of_pos_left hr,
        Real.exp_le_exp, neg_le_neg_iff]; rfl)
    exact hEq.symm ▸ hC.isClosed.preimage continuous_subtype_val
  let C : ProperCylindricalEnd (d := d) (𝓡 d) S X := ⟨B', A, hClosed⟩
  refine ⟨C, ?_, ?_⟩
  · rintro x hx
    obtain ⟨y : O, hy⟩ := (show x.val ∈ B from hx)
    exact ⟨y.val, y.property.1, hy⟩
  · intro t ht
    let Rₜ := r * Real.exp (-t)
    exact hSet (ball (0 : E) Rₜ) (Ioi t)
      (fun x hx => (mem_ball_zero_iff.mp hx).trans (hRad t ht))
      (fun q => by rw [mem_ball_zero_iff, hNorm, mul_lt_mul_iff_of_pos_left hr,
        Real.exp_lt_exp, neg_lt_neg_iff]; rfl)

end

end Uniruledness.AbelianCover
