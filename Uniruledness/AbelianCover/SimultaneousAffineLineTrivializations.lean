import Uniruledness.AppendixA.ToricLineBundles
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact

/-!
# A finite affine refinement trivializing finitely many line modules
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory TopologicalSpace Uniruledness.AppendixA

universe u v w

noncomputable section

variable {X : Scheme.{u}}

private def restrictLineTrivialization {M : X.Modules} {V U : X.Opens}
    (h : V ≤ U) (e : M.restrict U.ι ≅ structureModule U.toScheme) :
    M.restrict V.ι ≅ structureModule V.toScheme :=
  restrictionFactorization (X.homOfLE h) U.ι V.ι (X.homOfLE_ι h) M ≪≫ restrictFrame (X.homOfLE h) e

set_option maxHeartbeats 4800000 in
set_option backward.isDefEq.respectTransparency false in
/-- On a quasi-compact scheme, any open cover has a finite affine
refinement on which all of a given finite family of line modules are
trivialized. -/
theorem finiteAffineRefinement_trivializes [CompactSpace X] {I : Type v} {G : Type w} [Fintype G]
    (U : I → X.Opens) (hU : iSup U = ⊤)
    (M : G → X.Modules) (hM : ∀ g, HasLocalFrames (M g)) :
    ∃ (n : ℕ) (V : Fin n → X.Opens) (ρ : Fin n → I),
      (iSup V = ⊤) ∧ (∀ i, IsAffineOpen (V i)) ∧ (∀ i, V i ≤ U (ρ i)) ∧
      ∀ g i, Nonempty ((M g).restrict (V i).ι ≅ structureModule (V i).toScheme) := by
  classical
  have hLocal (x : X) :
      ∃ (V : X.Opens) (i : I), x ∈ V ∧ IsAffineOpen V ∧ V ≤ U i ∧
        ∀ g, Nonempty ((M g).restrict V.ι ≅ structureModule V.toScheme) := by
    have hx : x ∈ iSup U := by rw [hU]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    choose W hW eW using fun g => hM g x
    let B := U i ⊓ Finset.univ.inf W
    have hInf (s : Finset G) : x ∈ s.inf W := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert g s _ hs =>
        rw [Finset.inf_insert]
        exact ⟨hW g, hs⟩
    have hB : x ∈ B := ⟨hi, hInf Finset.univ⟩
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVB⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hB B.isOpen
    have h' : V ≤ B := hVB
    refine ⟨V, i, hxV, hV, h'.trans inf_le_left, fun g => ?_⟩
    obtain ⟨e⟩ := eW g
    have hVG : V ≤ W g := h'.trans (inf_le_right.trans (Finset.inf_le (Finset.mem_univ g)))
    exact ⟨restrictLineTrivialization hVG e⟩
  choose W i hMem hAffine hRef hFrames using hLocal
  have hCover : Set.univ ⊆ ⋃ x : X, (W x : Set X) := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, hMem x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (W x : Set X))
    (fun x => (W x).isOpen) hCover
  let n := Fintype.card ↥s
  let e : Fin n ≃ ↥s := (Fintype.equivFin ↥s).symm
  let V (j : Fin n) := W (e j).val
  let ρ (j : Fin n) := i (e j).val
  refine ⟨n, V, ρ, ?_, fun j => hAffine (e j).val, fun j => hRef (e j).val,
    fun g j => hFrames (e j).val g⟩
  apply top_unique
  intro x _
  obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
  obtain ⟨hys, hxy⟩ := Set.mem_iUnion.mp hy
  let j := e.symm ⟨y, hys⟩
  have hj : (e j).val = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, hys⟩)
  exact Opens.mem_iSup.mpr ⟨j, show x ∈ W (e j).val from hj.symm ▸ hxy⟩

end

end Uniruledness.AbelianCover
