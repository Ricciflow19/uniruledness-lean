import Uniruledness.AbelianCover.FramedSurgeryCapTopology
import Uniruledness.AbelianCover.LowHomotopySphere
import Uniruledness.AbelianCover.HomotopyGroupInducedMap

/-! The disk coordinate of a framed surgery cap contracts while the
sphere coordinate has no homotopy below its dimension. -/

namespace Uniruledness.AbelianCover

open Function Metric Set
open scoped unitInterval

noncomputable section

universe u

variable {E V : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private abbrev Cap (b : ℝ) := {z : E × sphere (0 : V) 1 | ‖z.1‖ < b}

private theorem framedSurgeryCap_genLoop_nullhomotopic
    {N : Type*} [Fintype N] [Nonempty N] {b : ℝ} (x₀ : Cap (E := E) (V := V) b)
    (p : GenLoop N (Cap (E := E) (V := V) b) x₀)
    (hDim : Fintype.card N + 1 < Module.finrank ℝ V) :
    GenLoop.Homotopic p GenLoop.const := by
  have hP := (p : C(N → I, Cap (E := E) (V := V) b)).continuous
  let q : GenLoop N (sphere (0 : V) 1) x₀.val.2 :=
    ⟨⟨fun x => (p x).val.2, (continuous_snd.comp continuous_subtype_val).comp hP⟩,
      fun x hx => congrArg (fun z : Cap (E := E) (V := V) b => z.val.2) (GenLoop.boundary p x hx)⟩
  obtain ⟨H⟩ := sphere_genLoop_nullhomotopic_of_card_add_one_lt_finrank x₀.val.2 q hDim
  let d (z : I × (N → I)) := AffineMap.lineMap (p z.2).val.1 x₀.val.1 z.1.val
  have hD : Continuous d := by
    have h := (continuous_fst.comp continuous_subtype_val).comp hP
    unfold d
    simp only [AffineMap.lineMap_apply_module]
    have ht : Continuous (fun z : I × (N → I) => z.1.val) := continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub ht).smul (h.comp continuous_snd)).add (ht.smul continuous_const)
  have hIn (z : I × (N → I)) : ‖d z‖ < b := by
    have hA : (p z.2).val.1 ∈ ball (0 : E) b := by
      rw [mem_ball, dist_zero_right]
      exact (p z.2).property
    have hB : x₀.val.1 ∈ ball (0 : E) b := by
      rw [mem_ball, dist_zero_right]
      exact x₀.property
    have h := (convex_ball (0 : E) b).lineMap_mem hA hB z.1.property
    simpa [mem_ball, dist_zero_right, d] using h
  refine ⟨{ toFun := fun z => ⟨(d z, H z), hIn z⟩
            continuous_toFun := (hD.prodMk H.continuous).subtype_mk _
            map_zero_left := fun x => ?_
            map_one_left := fun x => ?_
            prop' := fun t x hx => ?_ }⟩
  · apply Subtype.ext
    exact Prod.ext (AffineMap.lineMap_apply_zero _ _) (H.apply_zero x)
  · apply Subtype.ext
    exact Prod.ext (AffineMap.lineMap_apply_one _ _) (H.apply_one x)
  · apply Subtype.ext
    refine Prod.ext ?_ (H.prop' t x hx)
    change AffineMap.lineMap (p x).val.1 x₀.val.1 t.val = (p x).val.1
    rw [GenLoop.boundary p x hx, AffineMap.lineMap_same_apply]

/-- In degrees below the cap sphere's dimension, the entire framed
surgery cap has trivial homotopy groups. -/
theorem framedSurgeryCap_homotopyGroup_subsingleton
    {N : Type*} [Fintype N] [Nonempty N] {b : ℝ} (x₀ : Cap (E := E) (V := V) b)
    (hDim : Fintype.card N + 1 < Module.finrank ℝ V) :
    Subsingleton (HomotopyGroup N (Cap (E := E) (V := V) b) x₀) := by
  refine ⟨fun a b => ?_⟩
  induction a, b using Quotient.inductionOn₂ with
  | _ p q =>
    exact Quotient.sound ((framedSurgeryCap_genLoop_nullhomotopic x₀ p hDim).trans
      (framedSurgeryCap_genLoop_nullhomotopic x₀ q hDim).symm)

variable {W : Type u} {Y : Type*} [TopologicalSpace W] [TopologicalSpace Y]

set_option maxHeartbeats 4500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A based sphere in the overlap of the retained piece and the
surgery cap is killed by the gluing if the cap sphere has dimension
at least three. -/
theorem framedSurgery_overlap_secondHomotopy_map_eq_one
    {b : ℝ} (e : OpenPartialHomeomorph W (Cap (E := E) (V := V) b)) (f : C(Y, W))
    (hF : ∀ y, f y ∈ e.source) (y₀ : Y) (hDim : 3 < Module.finrank ℝ V) :
    let i : C(W, OpenOverlapGlue e) :=
      ⟨openOverlapGlueInl e, (openOverlapGlueInl_isOpenEmbedding e).continuous⟩
    ∀ k : HomotopyGroup (Fin 2) Y y₀, homotopyGroupInducedMap (N := Fin 2) (x := y₀) (i.comp f) rfl k = 1 := by
  intro i k
  let j : C(Cap (E := E) (V := V) b, OpenOverlapGlue e) :=
    ⟨openOverlapGlueInr e, (openOverlapGlueInr_isOpenEmbedding e).continuous⟩
  let g : C(Y, Cap (E := E) (V := V) b) :=
    ⟨fun y => e (f y), e.continuousOn.comp_continuous f.continuous hF⟩
  have hGlue (y : Y) : j (g y) = i (f y) := ((openOverlapGlueInl_eq_inr_iff e (f y) (g y)).mpr ⟨hF y, rfl⟩).symm
  let T := framedSurgeryCap_homotopyGroup_subsingleton (N := Fin 2) (g y₀) (by simpa using hDim)
  have hZero : homotopyGroupInducedMap (N := Fin 2) g rfl k = 1 := T.elim _ _
  have hComp := homotopyGroupInducedMap_comp (N := Fin 2) g (rfl : g y₀ = g y₀) j (hGlue y₀)
  have hComp' : homotopyGroupInducedMap (N := Fin 2) (x := y₀) (i.comp f) rfl =
      (homotopyGroupInducedMap j (hGlue y₀)).comp (homotopyGroupInducedMap g rfl) :=
    (homotopyGroupInducedMap_congr (fun y => (hGlue y).symm) rfl (hGlue y₀)).trans hComp
  rw [hComp']
  change homotopyGroupInducedMap j (hGlue y₀) (homotopyGroupInducedMap g rfl k) = 1
  rw [hZero, map_one]

end

end Uniruledness.AbelianCover
