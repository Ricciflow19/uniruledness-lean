import Uniruledness.AbelianCover.MorseTraceRadialCoordinates

/-! The local collar of a surgery trace is a rectangular height-radius
strip with the two original angular parameters. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev Sphere (E : Type*) [NormedAddCommGroup E] := sphere (0 : E) 1
private abbrev I (m n : ℕ) := (J (ℝ × ℝ)).prod ((𝓡 m).prod (𝓡 n))

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m n : ℕ} [Fact (finrank ℝ E = m + 1)] [Fact (finrank ℝ V = n + 1)]

/-- The regular annular collar in the quadratic handle, restricted
by both the height and the total squared radius. -/
def morseTraceAngularRegion (l u A B : ℝ) : Opens (E × V) :=
  ⟨{w | quadraticMorseFunction w ∈ Ioo l u ∧ quadraticMorseSquaredRadius w ∈ Ioo A B},
    (isOpen_Ioo.preimage ((continuous_snd.norm.pow 2).sub (continuous_fst.norm.pow 2))).inter
      (isOpen_Ioo.preimage ((continuous_fst.norm.pow 2).add (continuous_snd.norm.pow 2)))⟩

set_option maxHeartbeats 11400000 in
/-- Smooth height and squared-radius coordinates on a compact-width
quadratic handle collar, with both angles retained. -/
def morseTraceAngularCollarDiffeomorph {l u A B : ℝ}
    (hl : -A ≤ l) (hu : u ≤ A) :
    (morseTraceRadialStrip l u A B × (Sphere E × Sphere V)) ≃ₘ^∞⟮I m n, J (E × V)⟯
      morseTraceAngularRegion (E := E) (V := V) l u A B := by
  let S := morseTraceRadialStrip l u A B
  let U := morseTraceAngularRegion (E := E) (V := V) l u A B
  let C := quadraticMorseRadialBand × (Sphere E × Sphere V)
  let N := quadraticMorseNonzeroDirections E V
  let D := quadraticMorseRegularBandDiffeomorph (E := E) (V := V) (m := m) (n := n)
  have hStrip (z : S) : z.val ∈ quadraticMorseRadialBand := by
    change |z.val.1| < z.val.2
    have hh : |z.val.1| < A := abs_lt.mpr ⟨hl.trans_lt z.property.1.1, z.property.1.2.trans_le hu⟩
    exact hh.trans z.property.2.1
  let i (z : S × (Sphere E × Sphere V)) : C := (⟨z.1.val, hStrip z.1⟩, z.2)
  have hNonzero (w : U) : w.val ∈ N := by
    have hA : |quadraticMorseFunction w.val| < A :=
      abs_lt.mpr ⟨hl.trans_lt w.property.1.1, w.property.1.2.trans_le hu⟩
    have hR := hA.trans w.property.2.1
    change w.val.1 ≠ 0 ∧ w.val.2 ≠ 0
    constructor
    · intro hz
      simp [quadraticMorseFunction, quadraticMorseSquaredRadius, hz,
        abs_of_nonneg (sq_nonneg ‖w.val.2‖)] at hR
    · intro hz
      simp [quadraticMorseFunction, quadraticMorseSquaredRadius, hz,
        abs_of_nonneg (sq_nonneg ‖w.val.1‖)] at hR
  let j (w : U) : N := ⟨w.val, hNonzero w⟩
  let F₀ (z : S × (Sphere E × Sphere V)) := (D (i z)).val
  let G₀ (w : U) := D.symm (j w)
  have hHeight (z : C) : (quadraticMorseFunction (D z).val, quadraticMorseSquaredRadius (D z).val) = z.1.val :=
    quadraticMorseRegularBand_height_radius z
  have hF (z : S × (Sphere E × Sphere V)) : F₀ z ∈ U := by
    have h := hHeight (i z)
    change quadraticMorseFunction (F₀ z) ∈ Ioo l u ∧ quadraticMorseSquaredRadius (F₀ z) ∈ Ioo A B
    rw [show quadraticMorseFunction (F₀ z) = z.1.val.1 from congrArg Prod.fst h,
      show quadraticMorseSquaredRadius (F₀ z) = z.1.val.2 from congrArg Prod.snd h]
    exact z.1.property
  have hG (w : U) : (G₀ w).1.val ∈ S := by
    have h := hHeight (G₀ w)
    change (quadraticMorseFunction (D (D.symm (j w))).val,
      quadraticMorseSquaredRadius (D (D.symm (j w))).val) = _ at h
    rw [D.apply_symm_apply] at h
    rw [← h]
    exact w.property
  let F (z : S × (Sphere E × Sphere V)) : U := ⟨F₀ z, hF z⟩
  let G (w : U) : S × (Sphere E × Sphere V) := (⟨(G₀ w).1.val, hG w⟩, (G₀ w).2)
  have hI₁ : ContMDiff (I m n) (J (ℝ × ℝ)) ∞ (fun z : S × (Sphere E × Sphere V) => (i z).1) :=
    (ContMDiff.subtypeVal_comp_iff quadraticMorseRadialBand _).mp
      ((contMDiff_subtype_val (U := S)).comp contMDiff_fst)
  have hI : ContMDiff (I m n) (I m n) ∞ i := hI₁.prodMk contMDiff_snd
  have hJ : ContMDiff (J (E × V)) (J (E × V)) ∞ j :=
    (ContMDiff.subtypeVal_comp_iff N _).mp contMDiff_subtype_val
  refine
    { toFun := F
      invFun := G
      left_inv := ?_
      right_inv := ?_
      contMDiff_toFun := ?_
      contMDiff_invFun := ?_ }
  · intro z
    have he : G₀ (F z) = i z := D.symm_apply_apply (i z)
    exact Prod.ext (Subtype.ext (congrArg (fun v : C => v.1.val) he))
      (show (G₀ (F z)).2 = (i z).2 from congrArg Prod.snd he)
  · intro w
    apply Subtype.ext
    change (D (i (G w))).val = w.val
    have hIG : i (G w) = G₀ w := rfl
    rw [hIG]
    exact congrArg (fun z : N => z.val) (D.apply_symm_apply (j w))
  · change ContMDiff (I m n) (J (E × V)) ∞ F
    apply (ContMDiff.subtypeVal_comp_iff U _).mp
    change ContMDiff (I m n) (J (E × V)) ∞ F₀
    exact (contMDiff_subtype_val (U := N)).comp (D.contMDiff.comp hI)
  · have hD : ContMDiff (J (E × V)) (I m n) ∞ G₀ := D.symm.contMDiff.comp hJ
    have hFst : ContMDiff (I m n) (J (ℝ × ℝ)) ∞ (Prod.fst : C → quadraticMorseRadialBand) :=
      contMDiff_fst
    have hSnd : ContMDiff (I m n) ((𝓡 m).prod (𝓡 n)) ∞ (Prod.snd : C → Sphere E × Sphere V) :=
      contMDiff_snd
    change ContMDiff (J (E × V)) (I m n) ∞ G
    have hGS : ContMDiff (J (E × V)) (J (ℝ × ℝ)) ∞ (fun w => (⟨(G₀ w).1.val, hG w⟩ : S)) := by
      apply (ContMDiff.subtypeVal_comp_iff S _).mp
      change ContMDiff (J (E × V)) (J (ℝ × ℝ)) ∞ (fun w => (G₀ w).1.val)
      exact (contMDiff_subtype_val (U := quadraticMorseRadialBand)).comp (hFst.comp hD)
    exact hGS.prodMk (hSnd.comp hD)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
/-- The squared-radius collar map has the prescribed height,
radius and unit directions. -/
theorem morseTraceAngularCollarDiffeomorph_apply {l u A B : ℝ}
    (hl : -A ≤ l) (hu : u ≤ A)
    (z : morseTraceRadialStrip l u A B × (Sphere E × Sphere V)) :
    (morseTraceAngularCollarDiffeomorph (m := m) (n := n) hl hu z).val =
      quadraticMorseCollarPath z.1.val.2 z.2.1 z.2.2 z.1.val.1 := rfl

end

end Uniruledness.AbelianCover
