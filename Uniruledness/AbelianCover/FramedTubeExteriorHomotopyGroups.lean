import Uniruledness.AbelianCover.FramedTubeHomotopyGroups
import Uniruledness.AbelianCover.FramedTubeRadialPushOff

/-! A radial push identifies the homotopy of a tube exterior with the
homotopy of the core complement, also at the level of based maps. -/

namespace Uniruledness.AbelianCover

open Function Metric Set
open scoped unitInterval

noncomputable section

universe u

variable {E V W : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [TopologicalSpace W]
  {N : Type*} [Fintype N] [Nonempty N] [DecidableEq N]

private abbrev Sphere (E : Type u) [NormedAddCommGroup E] := sphere (0 : E) 1

set_option maxHeartbeats 3000000 in
/-- The inclusion of the radial exterior into the punctured tube
complement induces an isomorphism on each based homotopy group. -/
theorem framedTube_radialExterior_to_radialPositive_homotopyGroup_bijective
    (tube : OpenPartialHomeomorph (Sphere E × V) W)
    {a c b r : ℝ} (ha : 0 < a) (hac : a < c) (hcb : c < b) (hbr : b < r)
    (hTube : tube.source = univ ×ˢ ball (0 : V) r)
    (ρ : W → ℝ) (hρ : Continuous ρ)
    (hRadius : ∀ p v, ‖v‖ ≤ b → ρ (tube (p, v)) = ‖v‖)
    (hBelow : ρ ⁻¹' Iio b = tube '' (univ ×ˢ ball (0 : V) b))
    (x₀ : {w : W | a < ρ w}) (hBase : c ≤ ρ x₀.val) :
    let U := {w : W | a < ρ w}
    let D := {w : W | 0 < ρ w}
    let i : C(U, D) := ⟨fun x => ⟨x.val, ha.trans x.property⟩, continuous_subtype_val.subtype_mk _⟩
    Bijective (homotopyGroupInducedMap (N := N) (x := x₀) i rfl) := by
  intro U D i
  let M := framedTube_radialExterior_motion tube (ha.trans hac) hcb hbr hTube ρ hρ hRadius hBelow
  let g : C(D, U) :=
    ⟨fun x => ⟨M.motion (1, x), hac.trans_le (M.finish x)⟩,
      (M.motion.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  have hG : g (i x₀) = x₀ := Subtype.ext (M.fix (1, i x₀) hBase)
  let Hleft : (ContinuousMap.id U).HomotopyRel (g.comp i) {x₀} :=
    { toFun := fun z => ⟨M.motion (z.1, i z.2), z.2.2.trans_le (M.radius_le (z.1, i z.2))⟩
      continuous_toFun := (M.motion.continuous.comp
        (continuous_fst.prodMk (i.continuous.comp continuous_snd))).subtype_mk _
      map_zero_left := fun x => Subtype.ext (M.start (i x))
      map_one_left := fun _ => rfl
      prop' := fun t x hx => by
        have he : x = x₀ := mem_singleton_iff.mp hx
        subst x
        exact Subtype.ext (M.fix (t, i x₀) hBase) }
  let Hright : (ContinuousMap.id D).HomotopyRel (i.comp g) {i x₀} :=
    { toFun := fun z => ⟨M.motion z, show 0 < ρ (M.motion z) from
          (show 0 < ρ z.2.1 from z.2.2).trans_le (M.radius_le z)⟩
      continuous_toFun := M.motion.continuous.subtype_mk _
      map_zero_left := fun x => Subtype.ext (M.start x)
      map_one_left := fun _ => rfl
      prop' := fun t x hx => by
        have he : x = i x₀ := mem_singleton_iff.mp hx
        subst x
        exact Subtype.ext (M.fix (t, i x₀) hBase) }
  let fπ := homotopyGroupInducedMap (N := N) (x := x₀) i rfl
  let gπ := homotopyGroupInducedMap (N := N) g hG
  have hLeft : gπ.comp fπ = MonoidHom.id _ :=
    (homotopyGroupInducedMap_comp (N := N) i (rfl : i x₀ = i x₀) g hG).symm.trans
      ((homotopyGroupInducedMap_eq_of_homotopyRel_singleton rfl hG Hleft).symm.trans
        homotopyGroupInducedMap_id)
  have hRight : fπ.comp gπ = MonoidHom.id _ :=
    (homotopyGroupInducedMap_comp (N := N) g hG i (rfl : i x₀ = i x₀)).symm.trans
      ((homotopyGroupInducedMap_eq_of_homotopyRel_singleton (x := i x₀)
        (f := ContinuousMap.id D) (g := i.comp g) rfl (congrArg i hG) Hright).symm.trans
        homotopyGroupInducedMap_id)
  exact ⟨(show LeftInverse gπ fπ from fun x => DFunLike.congr_fun hLeft x).injective,
    (show RightInverse gπ fπ from fun x => DFunLike.congr_fun hRight x).surjective⟩

variable [FiniteDimensional ℝ V]

/-- The exterior surjects on homotopy groups in degrees below the
codimension of the framed core. -/
theorem framedTube_radialExterior_homotopyGroup_surjective
    (tube : OpenPartialHomeomorph (Sphere E × V) W)
    {a c b r : ℝ} (ha : 0 < a) (hac : a < c) (hcb : c < b) (hbr : b < r)
    (hTube : tube.source = univ ×ˢ ball (0 : V) r)
    (ρ : W → ℝ) (hρ : Continuous ρ)
    (hRadius : ∀ p v, ‖v‖ ≤ b → ρ (tube (p, v)) = ‖v‖)
    (hBelow : ρ ⁻¹' Iio b = tube '' (univ ×ˢ ball (0 : V) b))
    (x₀ : {w : W | a < ρ w}) (hBase : c ≤ ρ x₀.val) (hDim : Fintype.card N < Module.finrank ℝ V) :
    Surjective (homotopyGroupInducedMap (N := N) (x := x₀) ⟨Subtype.val, continuous_subtype_val⟩ rfl) := by
  let U := {w : W | a < ρ w}
  let D := {w : W | 0 < ρ w}
  let i : C(U, D) := ⟨fun x => ⟨x.val, ha.trans x.property⟩, continuous_subtype_val.subtype_mk _⟩
  let j : C(D, W) := ⟨Subtype.val, continuous_subtype_val⟩
  have hi := (framedTube_radialExterior_to_radialPositive_homotopyGroup_bijective (N := N)
    tube ha hac hcb hbr hTube ρ hρ hRadius hBelow x₀ hBase).surjective
  have hj := framedTube_radialPositive_homotopyGroup_surjective (N := N)
    tube (ha.trans (hac.trans hcb)) hbr hTube ρ hρ hRadius hBelow (i x₀) hDim
  have hComp := homotopyGroupInducedMap_comp (N := N) i (rfl : i x₀ = i x₀) j (rfl : j (i x₀) = x₀.val)
  have hChange := homotopyGroupInducedMap_congr (N := N)
    (f := (⟨Subtype.val, continuous_subtype_val⟩ : C(U, W))) (g := j.comp i)
    (fun _ => rfl) (rfl : x₀.val = x₀.val) rfl
  rw [hChange, hComp]
  exact hj.comp hi

/-- The exterior is unchanged on the homotopy groups whose degree
plus one is below the codimension of the framed core. -/
theorem framedTube_radialExterior_homotopyGroup_bijective
    (tube : OpenPartialHomeomorph (Sphere E × V) W)
    {a c b r : ℝ} (ha : 0 < a) (hac : a < c) (hcb : c < b) (hbr : b < r)
    (hTube : tube.source = univ ×ˢ ball (0 : V) r)
    (ρ : W → ℝ) (hρ : Continuous ρ)
    (hRadius : ∀ p v, ‖v‖ ≤ b → ρ (tube (p, v)) = ‖v‖)
    (hBelow : ρ ⁻¹' Iio b = tube '' (univ ×ˢ ball (0 : V) b))
    (x₀ : {w : W | a < ρ w}) (hBase : c ≤ ρ x₀.val) (hDim : Fintype.card N + 1 < Module.finrank ℝ V) :
    Bijective (homotopyGroupInducedMap (N := N) (x := x₀) ⟨Subtype.val, continuous_subtype_val⟩ rfl) := by
  refine ⟨?_, framedTube_radialExterior_homotopyGroup_surjective tube ha hac hcb hbr hTube
    ρ hρ hRadius hBelow x₀ hBase (lt_trans (Nat.lt_succ_self _) hDim)⟩
  let U := {w : W | a < ρ w}
  let D := {w : W | 0 < ρ w}
  let i : C(U, D) := ⟨fun x => ⟨x.val, ha.trans x.property⟩, continuous_subtype_val.subtype_mk _⟩
  let j : C(D, W) := ⟨Subtype.val, continuous_subtype_val⟩
  have hi := (framedTube_radialExterior_to_radialPositive_homotopyGroup_bijective (N := N)
    tube ha hac hcb hbr hTube ρ hρ hRadius hBelow x₀ hBase).injective
  have hj := framedTube_radialPositive_homotopyGroup_injective (N := N)
    tube (ha.trans (hac.trans hcb)) hbr hTube ρ hρ hRadius hBelow (i x₀) hDim
  have hComp := homotopyGroupInducedMap_comp (N := N) i (rfl : i x₀ = i x₀) j (rfl : j (i x₀) = x₀.val)
  have hChange := homotopyGroupInducedMap_congr (N := N)
    (f := (⟨Subtype.val, continuous_subtype_val⟩ : C(U, W))) (g := j.comp i)
    (fun _ => rfl) (rfl : x₀.val = x₀.val) rfl
  rw [hChange, hComp]
  exact hj.comp hi

end

end Uniruledness.AbelianCover
