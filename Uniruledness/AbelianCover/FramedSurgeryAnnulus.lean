import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Uniruledness.AbelianCover.LogarithmicPolarHomeomorph

/-! The annular transition from the framed tube to the surgery handle. -/

namespace Uniruledness.AbelianCover

open Metric Set
open scoped ContDiff Manifold

noncomputable section

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private abbrev Sphere (E : Type*) [NormedAddCommGroup E] := sphere (0 : E) 1

/-- Put the radial coordinate first while keeping the sphere coordinates
in their original order. -/
def rearrangeSphereCylinder : (Sphere E × (ℝ × Sphere V)) ≃ₜ ((ℝ × Sphere E) × Sphere V) where
  toFun p := ((p.2.1, p.1), p.2.2)
  invFun p := (p.1.2, (p.1.1, p.2))
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Swap the radial variable between the two disk factors of the surgery.
The overlap maps preserve the radius and use the two sphere coordinates
in their original order. -/
theorem exists_framed_surgeryAnnulus_swap [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    {m n : ℕ} [Fact (Module.finrank ℝ E = m + 1)] [Fact (Module.finrank ℝ V = n + 1)]
    (p₀ : Sphere E) (q₀ : Sphere V) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ e : OpenPartialHomeomorph (Sphere E × V) (E × Sphere V),
      e.source = (univ ×ˢ {v : V | ‖v‖ ∈ Ioo a b}) ∧
      e.target = ({u : E | ‖u‖ ∈ Ioo a b} ×ˢ univ) ∧
      (∀ z ∈ e.source, (e z).1 = ‖z.2‖ • (z.1 : E) ∧
        ((e z).2 : V) = ‖z.2‖⁻¹ • z.2) ∧
      ContMDiffOn ((𝓡 m).prod (𝓘(ℝ, V))) ((𝓘(ℝ, E)).prod (𝓡 n)) ∞ e e.source ∧
      ContMDiffOn ((𝓘(ℝ, E)).prod (𝓡 n)) ((𝓡 m).prod (𝓘(ℝ, V))) ∞ e.symm e.target := by
  let A := logarithmicPolarAnnulus p₀ (Real.log a) (Real.log b)
  let B := logarithmicPolarAnnulus q₀ (Real.log a) (Real.log b)
  let L := (OpenPartialHomeomorph.refl (Sphere E)).prod B.symm
  let R := A.prod (OpenPartialHomeomorph.refl (Sphere V))
  let T := rearrangeSphereCylinder (E := E) (V := V)
  have hSourceA : A.source = Ioo (Real.log a) (Real.log b) ×ˢ univ := logarithmicPolarAnnulus_source _ _ _
  have hSourceB : B.source = Ioo (Real.log a) (Real.log b) ×ˢ univ := logarithmicPolarAnnulus_source _ _ _
  have hIm : T '' L.target = R.source := by
    change T '' (univ ×ˢ B.source) = A.source ×ˢ univ
    rw [hSourceA, hSourceB]
    ext z
    constructor
    · rintro ⟨⟨p, t, q⟩, hp, rfl⟩
      exact ⟨⟨hp.2.1, mem_univ _⟩, mem_univ _⟩
    · rintro ⟨hz, _⟩
      exact ⟨T.symm z, ⟨mem_univ _, ⟨hz.1, mem_univ _⟩⟩, T.apply_symm_apply z⟩
  let T' := T.toOpenPartialHomeomorphOfImageEq L.target L.open_target R.source hIm
  let e := (L.trans' T' rfl).trans' R rfl
  have hSource : e.source = univ ×ˢ {v : V | ‖v‖ ∈ Ioo a b} := by
    change univ ×ˢ B.target = _
    rw [show B.target = _ from logarithmicPolarAnnulus_target _ _ _, Real.exp_log ha, Real.exp_log (ha.trans hab)]
  have hTarget : e.target = {u : E | ‖u‖ ∈ Ioo a b} ×ˢ univ := by
    change A.target ×ˢ univ = _
    rw [show A.target = _ from logarithmicPolarAnnulus_target _ _ _, Real.exp_log ha, Real.exp_log (ha.trans hab)]
  have hA : A.target ⊆ (logarithmicPolarHomeomorph p₀).target := inter_subset_left
  have hB : B.target ⊆ (logarithmicPolarHomeomorph q₀).target := inter_subset_left
  refine ⟨e, hSource, hTarget, ?_, ?_, ?_⟩
  · intro z hz
    have hz₀ : 0 < ‖z.2‖ := by
      rw [hSource] at hz
      exact ha.trans hz.2.1
    have hB : z.2 ∈ B.target := hz.2
    have hB' : Real.exp (B.symm z.2).1 = ‖z.2‖ := Real.exp_log hz₀
    refine ⟨?_, ?_⟩
    · change Real.exp (B.symm z.2).1 • (z.1 : E) = ‖z.2‖ • (z.1 : E)
      rw [hB']
    · have he : Real.exp (B.symm z.2).1 • ((B.symm z.2).2 : V) = z.2 := B.right_inv hB
      change ((B.symm z.2).2 : V) = ‖z.2‖⁻¹ • z.2
      calc
        _ = ‖z.2‖⁻¹ • (Real.exp (B.symm z.2).1 • ((B.symm z.2).2 : V)) := by
          rw [smul_smul, hB', inv_mul_cancel₀ hz₀.ne', one_smul]
        _ = _ := congrArg (fun v : V => ‖z.2‖⁻¹ • v) he
  · have hL : ContMDiffOn ((𝓡 m).prod (𝓘(ℝ, V))) ((𝓡 m).prod ((𝓘(ℝ, ℝ)).prod (𝓡 n))) ∞ L L.source :=
      contMDiffOn_id.prodMap ((logarithmicPolarHomeomorph_symm_contMDiffOn q₀).mono hB)
    have hT : ContMDiff ((𝓡 m).prod ((𝓘(ℝ, ℝ)).prod (𝓡 n))) (((𝓘(ℝ, ℝ)).prod (𝓡 m)).prod (𝓡 n)) ∞ T :=
      (((contMDiff_fst.comp contMDiff_snd).prodMk contMDiff_fst).prodMk (contMDiff_snd.comp contMDiff_snd))
    have hR : ContMDiffOn (((𝓘(ℝ, ℝ)).prod (𝓡 m)).prod (𝓡 n)) ((𝓘(ℝ, E)).prod (𝓡 n)) ∞ R R.source :=
      (logarithmicPolarHomeomorph_contMDiff p₀).contMDiffOn.prodMap contMDiffOn_id
    exact hR.comp (hT.comp_contMDiffOn hL) (L.trans' T' rfl).mapsTo
  · have hR : ContMDiffOn ((𝓘(ℝ, E)).prod (𝓡 n)) (((𝓘(ℝ, ℝ)).prod (𝓡 m)).prod (𝓡 n)) ∞ R.symm R.target :=
      ((logarithmicPolarHomeomorph_symm_contMDiffOn p₀).mono hA).prodMap contMDiffOn_id
    have hT : ContMDiff (((𝓘(ℝ, ℝ)).prod (𝓡 m)).prod (𝓡 n)) ((𝓡 m).prod ((𝓘(ℝ, ℝ)).prod (𝓡 n))) ∞ T.symm :=
      ((contMDiff_snd.comp contMDiff_fst).prodMk ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd))
    have hL : ContMDiffOn ((𝓡 m).prod ((𝓘(ℝ, ℝ)).prod (𝓡 n))) ((𝓡 m).prod (𝓘(ℝ, V))) ∞ L.symm L.target :=
      contMDiffOn_id.prodMap (logarithmicPolarHomeomorph_contMDiff q₀).contMDiffOn
    exact hL.comp (hT.comp_contMDiffOn hR) (T'.trans' R rfl).mapsTo_symm

end

end Uniruledness.AbelianCover
