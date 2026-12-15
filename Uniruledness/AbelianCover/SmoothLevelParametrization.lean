import Uniruledness.AbelianCover.OpenPartialHomeomorphLevelRestriction
import Uniruledness.AbelianCover.RegularLevelLocalMaps

/-! Smooth product parametrizations of the part of a regular level inside a chart. -/

namespace Uniruledness.AbelianCover

open Function Set TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

variable {I M W F H P : Type*} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace P] [ChartedSpace H P]
  {f : M → ℝ} {a : ℝ} {d : ℕ}

private abbrev Model (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := 𝓘(ℝ, V)
private abbrev Coord (I : Type*) := I → ℝ

set_option maxHeartbeats 5000000 in
/-- A parametrization of a model level and its smooth inverse in ambient
coordinates restrict to both directions of a smooth chart of the actual level. -/
theorem RegularLevelAtlas.exists_chartLevelParametrization
    (A : RegularLevelAtlas (I := I) f a d) (J : ModelWithCorners ℝ F H)
    (e : OpenPartialHomeomorph M W) (g : W → ℝ)
    (he : ContMDiffOn (Model (Coord I)) (Model W) ∞ e e.source)
    (hei : ContMDiffOn (Model W) (Model (Coord I)) ∞ e.symm e.target)
    (hHeight : ∀ x ∈ e.source, g (e x) = f x)
    (p : {x // f x = a}) (q : {z // g z = a})
    (B : P ≃ₜ {z // g z = a})
    (hB : ContMDiff J (Model W) ∞ (Subtype.val ∘ B))
    (O : Opens W) (hO : ∀ z : {z // g z = a}, z.1 ∈ O)
    (ψ : O → P) (hψ : ContMDiff (Model W) J ∞ ψ)
    (hInv : ∀ z : {z // g z = a}, ψ ⟨z.1, hO z⟩ = B.symm z) :
    let := A.chartedSpace
    ∃ T : OpenPartialHomeomorph P {x // f x = a},
      T.source = (Subtype.val ∘ B) ⁻¹' e.target ∧ T.target = Subtype.val ⁻¹' e.source ∧
      ContMDiffOn J (Model (Coord (Fin d))) ∞ T T.source ∧
      ContMDiffOn (Model (Coord (Fin d))) J ∞ T.symm T.target ∧
      ∀ z ∈ T.source, (T z).1 = e.symm (B z).1 := by
  let := A.chartedSpace
  let L := restrictOpenPartialHomeomorphToLevel e f g a hHeight p q
  let T := B.transOpenPartialHomeomorph L.symm
  have hS : T.source = (Subtype.val ∘ B) ⁻¹' e.target := rfl
  have hT : T.target = Subtype.val ⁻¹' e.source := rfl
  have hEval (z : P) (hz : z ∈ T.source) : (T z).1 = e.symm (B z).1 :=
    restrictOpenPartialHomeomorphToLevel_symm_apply e f g a hHeight p q (B z) hz
  refine ⟨T, hS, hT, (A.contMDiffOn_into_iff J T T.open_source).mpr ?_, ?_, hEval⟩
  · exact (hei.comp hB.contMDiffOn (by rw [hS])).congr hEval
  · let V : Opens {x // f x = a} := ⟨T.target, T.open_target⟩
    let j (x : V) : O := ⟨(L x.1).1, hO (L x.1)⟩
    have hJ : ContMDiff (Model (Coord (Fin d))) (Model W) ∞ j := by
      apply (ContMDiff.subtypeVal_comp_iff O j).mp
      let i (x : V) : M := x.1.1
      have hi : ContMDiff (Model (Coord (Fin d))) (Model (Coord I)) ∞ i :=
        A.contMDiff_subtype_val.comp (_root_.contMDiff_subtype_val (U := V))
      have hIE (x : V) : i x ∈ e.source := by
        have hx : x.1 ∈ T.target := x.2
        rwa [hT] at hx
      have hE : ContMDiff (Model (Coord (Fin d))) (Model W) ∞ (e ∘ i) := fun x =>
        (he.contMDiffAt (e.open_source.mem_nhds (hIE x))).comp x (hi x)
      exact hE.congr fun x => restrictOpenPartialHomeomorphToLevel_apply e f g a hHeight p q x.1 (hIE x)
    have hJ' : ContMDiff (Model (Coord (Fin d))) J ∞ (fun x : V => T.symm x.1) :=
      (hψ.comp hJ).congr fun x => (hInv (L x.1)).symm
    intro x hx
    exact ((contMDiffAt_subtype_iff (U := V) (x := ⟨x, hx⟩)).mp (hJ' ⟨x, hx⟩)).contMDiffWithinAt

end

end Uniruledness.AbelianCover
