import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Homotopy.HomotopyGroup

/-! The based square model of the second homotopy group represents
based maps from the one-point compactification of the complex plane. -/

namespace Uniruledness.AbelianCover

open Function Set Topology TopologicalSpace
open scoped OnePoint unitInterval Topology Topology.Homotopy

noncomputable section

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- Collapsing the complement of an open subset gives a continuous
map to its one-point compactification. -/
def collapseOpenComplement (U : Opens X) : C(X, OnePoint U) := by
  classical
  let f (x : X) : OnePoint U := if hx : x ∈ U then (⟨x, hx⟩ : U) else ∞
  refine ⟨f, continuous_def.mpr fun s hs => ?_⟩
  by_cases h : ∞ ∈ s
  · have hK := ((OnePoint.isOpen_iff_of_mem h).mp hs).2
    have hClosed := (hK.image continuous_subtype_val).isClosed
    have hEq : (f ⁻¹' s)ᶜ = (Subtype.val : U → X) '' (((↑) : U → OnePoint U) ⁻¹' s)ᶜ := by
      ext x
      by_cases hx : x ∈ U
      · constructor
        · intro hz
          exact ⟨⟨x, hx⟩, by simpa only [mem_compl_iff, mem_preimage, f, dite_eq_left hx] using hz, rfl⟩
        · rintro ⟨y, hy, rfl⟩
          simpa only [mem_compl_iff, mem_preimage, f, dite_eq_left y.2] using hy
      · have hL : x ∉ (f ⁻¹' s)ᶜ := by
          simp only [mem_compl_iff, mem_preimage, not_not, f, dite_eq_right hx]
          exact h
        have hR : x ∉ (Subtype.val : U → X) '' (((↑) : U → OnePoint U) ⁻¹' s)ᶜ := by
          rintro ⟨y, _, rfl⟩
          exact hx y.2
        exact iff_of_false hL hR
    exact isClosed_compl_iff.mp (hEq.symm ▸ hClosed)
  · have hEq : f ⁻¹' s = (Subtype.val : U → X) '' (((↑) : U → OnePoint U) ⁻¹' s) := by
      ext x
      by_cases hx : x ∈ U
      · constructor
        · intro hz
          exact ⟨⟨x, hx⟩, by simpa only [mem_preimage, f, dite_eq_left hx] using hz, rfl⟩
        · rintro ⟨y, hy, rfl⟩
          simpa only [mem_preimage, f, dite_eq_left y.2] using hy
      · have hL : x ∉ f ⁻¹' s := by simpa only [mem_preimage, f, dite_eq_right hx] using h
        have hR : x ∉ (Subtype.val : U → X) '' (((↑) : U → OnePoint U) ⁻¹' s) := by
          rintro ⟨y, _, rfl⟩
          exact hx y.2
        exact iff_of_false hL hR
    rw [hEq]
    exact U.2.isOpenEmbedding_subtypeVal.isOpenMap _ ((OnePoint.isOpen_iff_of_notMem h).mp hs)

@[simp]
theorem collapseOpenComplement_coe (U : Opens X) (x : U) :
    collapseOpenComplement U x.1 = (x : OnePoint U) := by
  simp only [collapseOpenComplement, ContinuousMap.coe_mk, dite_eq_left x.2]

@[simp]
theorem collapseOpenComplement_of_notMem (U : Opens X) {x : X} (hx : x ∉ U) :
    collapseOpenComplement U x = ∞ := by
  simp only [collapseOpenComplement, ContinuousMap.coe_mk, dite_eq_right hx]

private def squareEmbedding (z : Fin 2 → ℝ) : I^(Fin 2) := fun i => unitInterval.sigmoid (z i)

private theorem squareEmbedding_range : range squareEmbedding = (Cube.boundary (Fin 2))ᶜ := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩ ⟨i, hi⟩
    have h : unitInterval.sigmoid (z i) ∈ Ioo (0 : I) 1 := unitInterval.range_sigmoid ▸ mem_range_self _
    exact hi.elim (ne_of_gt h.1) (ne_of_lt h.2)
  · intro hx
    have h (i : Fin 2) : ∃ r, unitInterval.sigmoid r = x i := by
      have h₀ : x i ≠ 0 := fun h => hx ⟨i, Or.inl h⟩
      have h₁ : x i ≠ 1 := fun h => hx ⟨i, Or.inr h⟩
      have hPos : x i ∈ Ioo (0 : I) 1 :=
        ⟨lt_of_le_of_ne bot_le h₀.symm, lt_of_le_of_ne le_top h₁⟩
      change x i ∈ range unitInterval.sigmoid
      rwa [unitInterval.range_sigmoid]
    choose z hz using h
    exact ⟨z, funext hz⟩

private theorem squareEmbedding_isOpenEmbedding : IsOpenEmbedding squareEmbedding :=
  IsOpenEmbedding.piMap (fun _ : Fin 2 => ⟨Topology.isEmbedding_sigmoid,
    unitInterval.range_sigmoid.symm ▸ isOpen_Ioo⟩)

private def squareInterior : Opens (I^(Fin 2)) :=
  ⟨range squareEmbedding, squareEmbedding_isOpenEmbedding.isOpen_range⟩

private def squareInteriorHomeomorph : squareInterior ≃ₜ ℂ :=
  squareEmbedding_isOpenEmbedding.isEmbedding.toHomeomorph.symm.trans
      ((Homeomorph.finTwoArrow (X := ℝ)).trans Complex.equivRealProdCLM.symm.toHomeomorph)

/-- The square maps to the compactified complex plane by collapsing
its boundary to infinity and identifying the open square with the
complex plane. -/
def squareBoundaryCollapse : C(I^(Fin 2), OnePoint ℂ) :=
  (⟨_, squareInteriorHomeomorph.onePointCongr.continuous⟩ : C(OnePoint squareInterior, OnePoint ℂ)).comp
    (collapseOpenComplement squareInterior)

/-- The collapsed square has the prescribed base value on its whole
boundary, including at the four corners. -/
theorem squareBoundaryCollapse_boundary (x : I^(Fin 2)) (hx : x ∈ Cube.boundary (Fin 2)) :
    squareBoundaryCollapse x = ∞ := by
  change squareInteriorHomeomorph.onePointCongr (collapseOpenComplement squareInterior x) = ∞
  have hNot : x ∉ squareInterior := by
    change x ∉ range squareEmbedding
    rw [squareEmbedding_range]
    exact fun h => h hx
  rw [collapseOpenComplement_of_notMem squareInterior hNot]
  rfl

private theorem squareBoundaryCollapse_coe (x : squareInterior) :
    squareBoundaryCollapse x.1 = (squareInteriorHomeomorph x : OnePoint ℂ) := by
  change squareInteriorHomeomorph.onePointCongr (collapseOpenComplement squareInterior x.1) = _
  rw [collapseOpenComplement_coe]
  rfl

private theorem mem_squareInterior_of_not_boundary (x : I^(Fin 2)) (hx : x ∉ Cube.boundary (Fin 2)) :
    x ∈ squareInterior := by
  change x ∈ range squareEmbedding
  rw [squareEmbedding_range]
  exact hx

/-- The collapse identifies exactly the boundary points of the square
with one another. Every interior point has a singleton fiber. -/
theorem squareBoundaryCollapse_eq_iff (s t : I^(Fin 2)) :
    squareBoundaryCollapse s = squareBoundaryCollapse t ↔
      s = t ∨ (s ∈ Cube.boundary (Fin 2) ∧ t ∈ Cube.boundary (Fin 2)) := by
  constructor
  · intro h
    by_cases hs : s ∈ Cube.boundary (Fin 2) <;> by_cases ht : t ∈ Cube.boundary (Fin 2)
    · exact Or.inr ⟨hs, ht⟩
    · let t' : squareInterior := ⟨t, mem_squareInterior_of_not_boundary t ht⟩
      rw [squareBoundaryCollapse_boundary s hs, squareBoundaryCollapse_coe t'] at h
      exact (OnePoint.infty_ne_coe _ h).elim
    · let s' : squareInterior := ⟨s, mem_squareInterior_of_not_boundary s hs⟩
      rw [squareBoundaryCollapse_coe s', squareBoundaryCollapse_boundary t ht] at h
      exact (OnePoint.coe_ne_infty _ h).elim
    · let s' : squareInterior := ⟨s, mem_squareInterior_of_not_boundary s hs⟩
      let t' : squareInterior := ⟨t, mem_squareInterior_of_not_boundary t ht⟩
      rw [squareBoundaryCollapse_coe s', squareBoundaryCollapse_coe t'] at h
      exact Or.inl (congrArg Subtype.val (squareInteriorHomeomorph.injective (OnePoint.coe_injective h)))
  · rintro (rfl | ⟨hs, ht⟩)
    · rfl
    · rw [squareBoundaryCollapse_boundary s hs, squareBoundaryCollapse_boundary t ht]

theorem squareBoundaryCollapse_surjective : Surjective squareBoundaryCollapse := by
  intro z
  induction z using OnePoint.rec with
  | infty =>
    exact ⟨fun _ => 0, squareBoundaryCollapse_boundary _ ⟨0, Or.inl rfl⟩⟩
  | coe z =>
    let t := squareInteriorHomeomorph.symm z
    refine ⟨t.1, (squareBoundaryCollapse_coe t).trans ?_⟩
    rw [squareInteriorHomeomorph.apply_symm_apply]

/-- The collapsed square is a quotient presentation of the two-sphere. -/
theorem squareBoundaryCollapse_isQuotientMap : IsQuotientMap squareBoundaryCollapse :=
  squareBoundaryCollapse.continuous.isClosedMap.isQuotientMap
    squareBoundaryCollapse.continuous squareBoundaryCollapse_surjective

/-- Turn a based parametrization of a sphere into a representative
of the second homotopy group. -/
def genLoop_of_compactifiedComplexPlane (s : C(OnePoint ℂ, X)) :
    Ω^ (Fin 2) X (s ∞) :=
  ⟨s.comp squareBoundaryCollapse, fun x hx => congrArg s (squareBoundaryCollapse_boundary x hx)⟩

end

end Uniruledness.AbelianCover
