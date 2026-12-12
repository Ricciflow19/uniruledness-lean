import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Sets.Opens

/-!
# Open neighborhoods of finite fibers of closed maps
-/

namespace Uniruledness.AbelianCover

open Set TopologicalSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- For a closed map, an open neighborhood of a fiber contains the
inverse image of an open neighborhood of its image point. -/
theorem exists_open_preimage_subset_of_closedMap (f : X → Y) (hf : IsClosedMap f)
    (y : Y) (U : Opens X) (hU : f ⁻¹' ({y} : Set Y) ⊆ U) :
    ∃ W : Opens Y, y ∈ W ∧ f ⁻¹' (W : Set Y) ⊆ U := by
  let W : Opens Y := ⟨(f '' (U : Set X)ᶜ)ᶜ, (hf _ U.isOpen.isClosed_compl).isOpen_compl⟩
  refine ⟨W, ?_, ?_⟩
  · rintro ⟨x, hx, hxy⟩
    exact hx (hU (mem_singleton_iff.mpr hxy))
  · intro x hx
    by_contra! hn
    exact hx ⟨x, hn, rfl⟩

/-- Prescribed neighborhoods of points in a finite fiber can be shrunk
to disjoint neighborhoods containing a full inverse image near the fiber. -/
theorem exists_disjoint_open_neighborhoods_of_finite_fiber [T2Space X]
    (f : X → Y) (hf : IsClosedMap f) (y : Y)
    (hFinite : (f ⁻¹' ({y} : Set Y)).Finite)
    (U : (f ⁻¹' ({y} : Set Y)) → Opens X) (hU : ∀ x, x.val ∈ U x) :
    ∃ W : (f ⁻¹' ({y} : Set Y)) → Opens X,
      (∀ x, x.val ∈ W x ∧ W x ≤ U x) ∧ Pairwise (fun x z => Disjoint (W x) (W z)) ∧
      ∃ V : Opens Y, y ∈ V ∧ f ⁻¹' (V : Set Y) ⊆ (iSup W : Opens X) := by
  obtain ⟨N, hN, hDisjoint⟩ := hFinite.t2_separation
  let W (x : f ⁻¹' ({y} : Set Y)) := U x ⊓ ⟨N x.val, (hN x.val).2⟩
  have hW (x : f ⁻¹' ({y} : Set Y)) : x.val ∈ W x ∧ W x ≤ U x :=
    ⟨⟨hU x, (hN x.val).1⟩, inf_le_left⟩
  refine ⟨W, hW, ?_, exists_open_preimage_subset_of_closedMap f hf y (iSup W) ?_⟩
  · intro x z hNe
    apply Opens.coe_disjoint.mp
    apply (hDisjoint x.property z.property (fun h => hNe (Subtype.ext h))).mono
    · exact fun p hp => hp.2
    · exact fun p hp => hp.2
  · intro x hx
    exact Opens.mem_iSup.mpr ⟨⟨x, hx⟩, (hW ⟨x, hx⟩).1⟩

end Uniruledness.AbelianCover
