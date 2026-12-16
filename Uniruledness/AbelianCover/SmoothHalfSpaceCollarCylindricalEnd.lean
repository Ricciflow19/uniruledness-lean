import Uniruledness.AbelianCover.HalfSpaceCollarInterior
import Uniruledness.AbelianCover.BoundarylessInteriorOpenMaps
import Uniruledness.AbelianCover.RealLinearManifoldModel
import Mathlib.Topology.UnitInterval

/-! A half-space boundary collar becomes a proper cylindrical end
of the interior by an exponential change of its time parameter. -/

namespace Uniruledness.AbelianCover

open Function Set TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev V (d : ℕ) := Fin d → ℝ
private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev H₁ := 𝓡∂ 1
private abbrev R := 𝓘(ℝ, ℝ)
private abbrev HalfLine := EuclideanHalfSpace 1
private abbrev Pos : Opens ℝ := ⟨Ioi 0, isOpen_Ioi⟩

variable {d : ℕ} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (d + 1)) W]
  [IsManifold (𝓡∂ (d + 1)) ∞ W]

private abbrev Ambient (d : ℕ) := 𝓡∂ (d + 1)

/-- The boundaryless interior expressed in ordinary vector
coordinates, with the same underlying open subset. -/
def halfSpaceInteriorRealChartedSpace :
    ChartedSpace (V (d + 1)) (manifoldInteriorOpen (Ambient d) (M := W)) :=
  letI := boundarylessInteriorChartedSpace (Ambient d) (M := W)
  realLinearChartedSpace (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (d + 1) => ℝ))

theorem halfSpaceInteriorReal_isManifold :
    letI := halfSpaceInteriorRealChartedSpace (d := d) (W := W)
    IsManifold 𝓘(ℝ, V (d + 1)) ∞ (manifoldInteriorOpen (Ambient d) (M := W)) :=
  letI := boundarylessInteriorChartedSpace (Ambient d) (M := W)
  letI := boundarylessInterior_isManifold (Ambient d) (M := W)
  realLinearChartedSpace_isManifold (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (d + 1) => ℝ))

variable {E H P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace P] [ChartedSpace H P]
  {I : ModelWithCorners ℝ E H} [BoundarylessManifold I P] [CompactSpace P] [T2Space W]
  {S : Opens HalfLine} {U : Opens W}

set_option maxHeartbeats 8000000 in
/-- A smooth half-space collar supplies a proper cylinder in the
boundaryless interior. Its open tails are precisely the positive
parts of sufficiently small open strips of the original collar. -/
theorem exists_properCylindricalEnd_with_section_homotopy_of_smoothHalfSpaceCollar
    (D : (P × S) ≃ₘ^∞⟮I.prod H₁, (Ambient d)⟯ U) (hS : (0 : HalfLine) ∈ S) :
    letI := halfSpaceInteriorRealChartedSpace (d := d) (W := W)
    ∃ (r : ℝ) (C : ProperCylindricalEnd (d := d) I P (manifoldInteriorOpen (Ambient d) (M := W))),
      0 < r ∧ (C.region : Set (manifoldInteriorOpen (Ambient d) (M := W))) ⊆ Subtype.val ⁻¹' (U : Set W) ∧
      (∀ t : ℝ, 0 < t →
        C.openTail t = Subtype.val ⁻¹' smoothHalfSpaceCollarStrip D (Iio (r * Real.exp (-t)))) ∧
      ∀ t : Pos, ∃ G : C(↥unitInterval × P, U),
        (∀ p, G (0, p) = D (p, ⟨0, hS⟩)) ∧
        ∀ p, (G (1, p)).val = (C.identify (p, t)).val.val := by
  let X := manifoldInteriorOpen (Ambient d) (M := W)
  letI := boundarylessInteriorChartedSpace (Ambient d) (M := W)
  letI := boundarylessInterior_isManifold (Ambient d) (M := W)
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (d + 1) => ℝ)
  letI := halfSpaceInteriorRealChartedSpace (d := d) (W := W)
  let D₀ : X ≃ₘ^∞⟮𝓘(ℝ, Euc (d + 1)), 𝓘(ℝ, V (d + 1))⟯ X :=
    { toEquiv := Equiv.refl X
      contMDiff_toFun := contMDiff_id_to_realLinearChartedSpace (M := X) L
      contMDiff_invFun := contMDiff_id_from_realLinearChartedSpace (M := X) L }
  obtain ⟨r, hr, hRadius⟩ := exists_halfSpaceCollar_closed_radius S hS
  let T := positiveHalfCollarInterval r
  have hTS : T ≤ S := fun x hx => hRadius x (show 0 < x.val 0 ∧ x.val 0 < r from hx).2.le
  let A := restrictedSmoothProductCollarRegion D T
  let A' := opensInBoundarylessInterior (Ambient d) A
  let D₁ := restrictSmoothProductCollar D T hTS
  let D₂ := boundarylessInterior_openSubsetDiffeomorph (Ambient d) A (restrictedPositiveHalfSpaceCollar_subset_interior D r)
  let D₃ := diffeomorphRestrictOpens D₀ A' A' (fun _ => Iff.rfl)
  let τ := cylindricalCollarTimeDiffeomorph r hr
  let eTime : (P × Pos) ≃ₘ^∞⟮I.prod R, I.prod H₁⟯ (P × T) :=
    { toEquiv := (Equiv.refl P).prodCongr τ.toEquiv
      contMDiff_toFun := contMDiff_fst.prodMk (τ.contMDiff.comp contMDiff_snd)
      contMDiff_invFun := contMDiff_fst.prodMk (τ.symm.contMDiff.comp contMDiff_snd) }
  let E : (P × Pos) ≃ₘ^∞⟮I.prod R, 𝓘(ℝ, V (d + 1))⟯ A' :=
    eTime.trans (D₁.trans (D₂.trans D₃))
  have hE (p : P × Pos) :
      (E p).val.val = (D (p.1, Opens.inclusion hTS (τ p.2))).val := rfl
  have hRegion : (A' : Set X) ⊆ Subtype.val ⁻¹' (U : Set W) := by
    intro x hx
    obtain ⟨y, _, hy⟩ := (show x.val ∈ A from hx)
    change x.val ∈ U
    exact hy ▸ y.property
  have hStrip (B S' : Set ℝ) (hBound : ∀ u ∈ B, 0 < u → u < r)
      (hTime : ∀ t : Pos, t.val ∈ S' ↔ r * Real.exp (-t.val) ∈ B) :
      (Subtype.val '' {x : A' | (E.symm x).2.val ∈ S'} : Set X) =
        Subtype.val ⁻¹' smoothHalfSpaceCollarStrip D B := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      let p := E.symm a
      have ht : (Opens.inclusion hTS (τ p.2)).val.val 0 ∈ B := by
        rw [show (Opens.inclusion hTS (τ p.2)).val.val 0 = r * Real.exp (-p.2.val) from
          cylindricalCollarTimeDiffeomorph_coordinate r hr p.2]
        exact (hTime p.2).mp ha
      have hx := (hE p).symm
      rw [E.apply_symm_apply] at hx
      exact ⟨D (p.1, Opens.inclusion hTS (τ p.2)), ⟨_, ht, rfl⟩, hx⟩
    · rintro ⟨z, ⟨p, hp, rfl⟩, hx⟩
      have hp' : 0 < p.2.val.val 0 :=
        (smoothHalfSpaceCollar_mem_interior_iff D p).mp (hx.symm ▸ x.property)
      let u : T := ⟨p.2.val, hp', hBound _ hp hp'⟩
      let q : P × Pos := (p.1, τ.symm u)
      have hEq : Opens.inclusion hTS (τ q.2) = p.2 := by
        change Opens.inclusion hTS (τ (τ.symm u)) = p.2
        rw [τ.apply_symm_apply]
        rfl
      have hTime' : r * Real.exp (-q.2.val) = p.2.val.val 0 :=
        (cylindricalCollarTimeDiffeomorph_coordinate r hr q.2).symm.trans
          (congrArg (fun z : S => z.val.val 0) hEq)
      refine ⟨E q, ?_, Subtype.ext ((hE q).trans ?_)⟩
      · change (E.symm (E q)).2.val ∈ S'
        rw [E.symm_apply_apply]
        exact (hTime q.2).mpr (hTime'.symm ▸ hp)
      · rw [hEq, Prod.mk.eta, hx]
  have hExp (t : ℝ) : 0 < r * Real.exp (-t) := mul_pos hr (Real.exp_pos _)
  have hBound (t : ℝ) (ht : 0 < t) : r * Real.exp (-t) < r :=
    mul_lt_of_lt_one_right hr (Real.exp_lt_one_iff.mpr (by simpa using ht))
  have hClosed (t : ℝ) (ht : 0 < t) :
      IsClosed (Subtype.val '' {x : A' | t ≤ (E.symm x).2.val} : Set X) := by
    have hEq := hStrip (Iic (r * Real.exp (-t))) (Ici t)
      (fun u hu _ => hu.trans_lt (hBound t ht)) (fun q => by
        change t ≤ q.val ↔ r * Real.exp (-q.val) ≤ r * Real.exp (-t)
        rw [mul_le_mul_iff_of_pos_left hr, Real.exp_le_exp, neg_le_neg_iff])
    change IsClosed (Subtype.val '' {x : A' | (E.symm x).2.val ∈ Ici t} : Set X)
    rw [hEq]
    exact ((isCompact_smoothHalfSpaceCollar_closedStrip D (fun u hu => hRadius u (hu.trans (hBound t ht).le))).isClosed).preimage
      continuous_subtype_val
  let C : ProperCylindricalEnd (d := d) I P X :=
    { region := A', identify := E, closed_tail := hClosed }
  refine ⟨r, C, hr, hRegion, ?_, ?_⟩
  · intro t ht
    exact hStrip (Iio (r * Real.exp (-t))) (Ioi t)
      (fun u hu _ => hu.trans (hBound t ht)) (fun q => by
        change t < q.val ↔ r * Real.exp (-q.val) < r * Real.exp (-t)
        rw [mul_lt_mul_iff_of_pos_left hr, Real.exp_lt_exp, neg_lt_neg_iff])
  · intro t
    let u := Opens.inclusion hTS (τ t)
    let v (s : ↥unitInterval) : HalfLine :=
      ⟨s.val • u.val.val, by
        change 0 ≤ s.val * u.val.val 0
        exact mul_nonneg s.property.1 u.val.property⟩
    have hv (s : ↥unitInterval) : v s ∈ S := by
      apply hRadius
      change s.val * u.val.val 0 ≤ r
      exact (mul_le_of_le_one_left u.val.property s.property.2).trans (τ t).property.2.le
    let w (s : ↥unitInterval) : S := ⟨v s, hv s⟩
    have hw : Continuous w :=
      (continuous_subtype_val.smul continuous_const).subtype_mk _ |>.subtype_mk _
    let G : C(↥unitInterval × P, U) :=
      ⟨fun q => D (q.2, w q.1), D.continuous.comp (continuous_snd.prodMk (hw.comp continuous_fst))⟩
    have hStart : w 0 = ⟨0, hS⟩ := Subtype.ext (Subtype.ext (zero_smul ℝ _))
    have hEnd : w 1 = u := Subtype.ext (Subtype.ext (one_smul ℝ _))
    refine ⟨G, fun p => ?_, fun p => ?_⟩
    · change D (p, w 0) = D (p, ⟨0, hS⟩)
      rw [hStart]
    · change (D (p, w 1)).val = (E (p, t)).val.val
      rw [hEnd]
      exact (hE (p, t)).symm

/-- A smooth half-space collar supplies a proper cylinder in the
boundaryless interior. Its open tails are precisely the positive
parts of sufficiently small open strips of the original collar. -/
theorem exists_properCylindricalEnd_of_smoothHalfSpaceCollar
    (D : (P × S) ≃ₘ^∞⟮I.prod H₁, (Ambient d)⟯ U) (hS : (0 : HalfLine) ∈ S) :
    letI := halfSpaceInteriorRealChartedSpace (d := d) (W := W)
    ∃ (r : ℝ) (C : ProperCylindricalEnd (d := d) I P (manifoldInteriorOpen (Ambient d) (M := W))),
      0 < r ∧ (C.region : Set (manifoldInteriorOpen (Ambient d) (M := W))) ⊆ Subtype.val ⁻¹' (U : Set W) ∧
      ∀ t : ℝ, 0 < t →
        C.openTail t = Subtype.val ⁻¹' smoothHalfSpaceCollarStrip D (Iio (r * Real.exp (-t))) := by
  obtain ⟨r, C, hr, hRegion, hTail, _⟩ :=
    exists_properCylindricalEnd_with_section_homotopy_of_smoothHalfSpaceCollar D hS
  exact ⟨r, C, hr, hRegion, hTail⟩

end

end Uniruledness.AbelianCover
