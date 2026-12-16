import Uniruledness.AbelianCover.CubeRelativePuncture
import Uniruledness.AbelianCover.HomotopyGroupInducedMap
import Uniruledness.AbelianCover.CubePrismBoundaryPasting
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! Removing a point in an interior coordinate chart preserves
the based homotopy groups below the codimension threshold. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped unitInterval Topology Topology.Homotopy

noncomputable section

variable {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] {p : M}

private abbrev Punctured (p : M) := ↥(({p} : Set M)ᶜ)

set_option maxHeartbeats 4500000 in
/-- The inclusion of the point complement induces a bijection
on positive-degree homotopy groups in degrees at most n - 2. -/
theorem homotopyGroupInducedMap_puncture_bijective {m : ℕ} [NeZero m]
    (hmn : m + 1 < n) (c : OpenPartialHomeomorph M (Fin n → ℝ))
    (hp : p ∈ c.source) (h₀ : c p = 0) (x : Punctured p) :
    Bijective (homotopyGroupInducedMap (N := Fin m) (x := x) (y := x.val)
      (ContinuousMap.subtypeVal (({p} : Set M)ᶜ)) rfl) := by
  let Y := Punctured p
  let j : C(Y, M) := ContinuousMap.subtypeVal (({p} : Set M)ᶜ)
  have hClosed : IsClosed (Cube.boundary (Fin m)) := isClosed_cubeBoundary
  constructor
  · intro a b hab
    obtain ⟨a, rfl⟩ := Quotient.exists_rep a
    obtain ⟨b, rfl⟩ := Quotient.exists_rep b
    change Quotient.mk'' (postcomposeGenLoop j (show j x = x.val from rfl) a) =
      Quotient.mk'' (postcomposeGenLoop j (show j x = x.val from rfl) b) at hab
    apply Quotient.sound
    exact homotopicRel_in_puncture_of_homotopicRel_in_ambient c hp h₀ hmn hClosed (Quotient.exact hab)
  · intro b
    obtain ⟨b, rfl⟩ := Quotient.exists_rep b
    let f : C(I^(Fin m), M) := b.val
    have hAvoid (u : I^(Fin m)) (hu : u ∈ Cube.boundary (Fin m)) : f u ≠ p :=
      (GenLoop.boundary b u hu).symm ▸ x.property
    obtain ⟨g, H⟩ := exists_cube_map_to_puncture_homotopicRel c hp h₀
      (show m < n by omega) f hClosed.isCompact hAvoid
    have hG (u : I^(Fin m)) (hu : u ∈ Cube.boundary (Fin m)) : g u = x := by
      apply Subtype.ext
      exact (H.fst_eq_snd hu).symm.trans (GenLoop.boundary b u hu)
    let a : GenLoop (Fin m) Y x := ⟨g, hG⟩
    refine ⟨Quotient.mk'' a, ?_⟩
    change Quotient.mk'' (postcomposeGenLoop j (show j x = x.val from rfl) a) = Quotient.mk'' b
    exact Quotient.sound H.symm


/-- Paths through an interior chart can avoid its center
with endpoints fixed, so the puncture preserves path connectivity. -/
theorem pathConnectedSpace_puncture [PathConnectedSpace M] [Nonempty (Punctured p)]
    (hn : 1 < n) (c : OpenPartialHomeomorph M (Fin n → ℝ))
    (hp : p ∈ c.source) (h₀ : c p = 0) : PathConnectedSpace (Punctured p) := by
  let Y := Punctured p
  refine ⟨inferInstance, fun x y => ?_⟩
  let γ := PathConnectedSpace.somePath x.val y.val
  let e := Homeomorph.funUnique (Fin 1) I
  let F : C(I^(Fin 1), M) := γ.toContinuousMap.comp ⟨e, e.continuous⟩
  let K : Set (I^(Fin 1)) := {e.symm 0, e.symm 1}
  have hK : IsCompact K := (isCompact_singleton.insert _)
  have hF₀ : F (e.symm 0) = x.val := by
    change γ (e (e.symm 0)) = x.val
    rw [e.apply_symm_apply, γ.source]
  have hF₁ : F (e.symm 1) = y.val := by
    change γ (e (e.symm 1)) = y.val
    rw [e.apply_symm_apply, γ.target]
  have hAvoid (z : I^(Fin 1)) (hz : z ∈ K) : F z ≠ p := by
    rcases (show z = e.symm 0 ∨ z = e.symm 1 from hz) with rfl | rfl
    · exact hF₀.symm ▸ x.property
    · exact hF₁.symm ▸ y.property
  obtain ⟨g, H⟩ := exists_cube_map_to_puncture_homotopicRel c hp h₀ hn F hK hAvoid
  have hStart := H.fst_eq_snd (show e.symm 0 ∈ K from Or.inl rfl)
  have hEnd := H.fst_eq_snd (show e.symm 1 ∈ K from Or.inr rfl)
  refine ⟨{ toFun := fun t => g (e.symm t)
            continuous_toFun := g.continuous.comp e.symm.continuous
            source' := Subtype.ext (hStart.symm.trans hF₀)
            target' := Subtype.ext (hEnd.symm.trans hF₁) }⟩

/-- Removing an interior point in dimension at least three
from a simply connected space preserves simple connectivity. -/
theorem simplyConnectedSpace_puncture [SimplyConnectedSpace M] [Nonempty (Punctured p)]
    (hn : 2 < n) (c : OpenPartialHomeomorph M (Fin n → ℝ))
    (hp : p ∈ c.source) (h₀ : c p = 0) : SimplyConnectedSpace (Punctured p) := by
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨pathConnectedSpace_puncture
    (show 1 < n by omega) c hp h₀, ?_⟩
  intro x γ
  let eM := @HomotopyGroup.pi1EquivFundamentalGroup M _ x.val
  let eY := @HomotopyGroup.pi1EquivFundamentalGroup (Punctured p) _ x
  let : Subsingleton (HomotopyGroup (Fin 1) M x.val) := eM.injective.subsingleton
  let : Subsingleton (HomotopyGroup (Fin 1) (Punctured p) x) :=
    (homotopyGroupInducedMap_puncture_bijective (m := 1) hn c hp h₀ x).1.subsingleton
  let : Subsingleton (FundamentalGroup (Punctured p) x) := eY.symm.injective.subsingleton
  have he : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl x)) := Subsingleton.elim _ _
  exact Path.Homotopic.Quotient.eq.mp (congrArg FundamentalGroup.toPath he)

end

end Uniruledness.AbelianCover
