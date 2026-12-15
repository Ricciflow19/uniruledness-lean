import Uniruledness.AbelianCover.FramedTubeRelativeAvoidance
import Uniruledness.AbelianCover.FramedTubeRadialPushOff
import Mathlib.Topology.Homotopy.Path

/-! Connecting paths can be pushed off a framed core and out of a
smaller tube while retaining their endpoints in the exterior. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology
open scoped Topology unitInterval

noncomputable section

universe u

variable {E V W : Type u}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace W]

/-- Two points in the exterior that can be joined in the ambient
space can also be joined in the exterior, when the core has normal
codimension at least two. -/
theorem framedTube_radialExterior_joined
    (tube : OpenPartialHomeomorph (sphere (0 : E) 1 × V) W)
    {a c b r : ℝ} (ha : 0 < a) (hac : a < c) (hcb : c < b) (hbr : b < r)
    (hTube : tube.source = univ ×ˢ ball (0 : V) r)
    (ρ : W → ℝ) (hρ : Continuous ρ)
    (hRadius : ∀ p v, ‖v‖ ≤ b → ρ (tube (p, v)) = ‖v‖)
    (hBelow : ρ ⁻¹' Iio b = tube '' (univ ×ˢ ball (0 : V) b))
    (hDim : 1 < finrank ℝ V) (x y : {z : W | a < ρ z})
    (hPath : Joined x.val y.val) : Joined x y := by
  let P := {z : W | 0 < ρ z}
  let U := {z : W | a < ρ z}
  let x' : P := ⟨x.val, ha.trans x.property⟩
  let y' : P := ⟨y.val, ha.trans y.property⟩
  let p := hPath.some
  let emb : C(I, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  let ret : C(ℝ, I) := ⟨projIcc 0 1 zero_le_one, continuous_projIcc (h := zero_le_one)⟩
  have hRet : LeftInverse ret emb := fun z => projIcc_val zero_le_one z
  have hEnds : IsCompact ({0, 1} : Set I) := (isCompact_singleton (x := (1 : I))).insert 0
  have hEnd (t : I) (ht : t ∈ ({0, 1} : Set I)) : 0 < ρ (p t) := by
    rcases (show t = 0 ∨ t = 1 by simpa only [mem_insert_iff, mem_singleton_iff] using ht) with h | h
    · rw [h, p.source]
      exact x'.property
    · rw [h, p.target]
      exact y'.property
  obtain ⟨g, ⟨H⟩⟩ := framedTube_exists_relative_push_off tube (ha.trans (hac.trans hcb)) hbr hTube
    ρ hρ hRadius hBelow emb ret hRet (by simpa using hDim) p.toContinuousMap hEnds hEnd
  let q : Path x' y' := {
    toFun := g
    continuous_toFun := g.continuous
    source' := Subtype.ext ((H.fst_eq_snd (mem_insert 0 {1})).symm.trans p.source)
    target' := Subtype.ext ((H.fst_eq_snd (mem_insert_of_mem 0 (mem_singleton 1))).symm.trans p.target) }
  let A := framedTube_radialExterior_homotopyEquiv tube ha hac hcb hbr hTube ρ hρ hRadius hBelow
  have hQ : Joined (A.invFun x') (A.invFun y') := (show Joined x' y' from ⟨q⟩).map A.invFun.continuous
  obtain ⟨H'⟩ := A.left_inv
  exact (show Joined x (A.invFun x') from ⟨H'.symm.evalAt x⟩).trans
    (hQ.trans (show Joined (A.invFun y') y from ⟨H'.evalAt y⟩))

end

end Uniruledness.AbelianCover
