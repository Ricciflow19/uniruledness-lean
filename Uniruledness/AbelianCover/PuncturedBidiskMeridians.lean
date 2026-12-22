import Mathlib.Analysis.Normed.Module.Convex
import Uniruledness.AbelianCover.PuncturedComplexDiskFundamentalGroup

/-!
# Reducing a bidisk meridian to its active circle coordinate
-/

namespace Uniruledness.AbelianCover

open Set Path.Homotopic Path.Homotopic.Quotient

noncomputable section

private def signedHalfDisk (ρ s : ℝ) : Set ℂ :=
  Metric.ball 0 ρ ∩ {z | 0 < s * z.re}

private theorem signedHalfDisk_convex (ρ s : ℝ) : Convex ℝ (signedHalfDisk ρ s) :=
  (convex_ball _ _).inter ((convex_Ioi (0 : ℝ)).linear_preimage
    (s • Complex.reCLM.toLinearMap))

private def signedHalfDiskInclusion (ρ s : ℝ) : C(signedHalfDisk ρ s, puncturedComplexDisk ρ) :=
  ⟨fun z => ⟨z.val, z.property.1, fun h => by
    have hw : 0 < s * z.val.re := z.property.2
    rw [mem_singleton_iff.mp h] at hw
    simpa using hw⟩, continuous_subtype_val.subtype_mk _⟩

set_option maxRecDepth 3072 in
set_option maxHeartbeats 13000000 in
/-- A loop in a punctured disk is null homotopic if one signed real
coordinate is positive along its entire image. -/
theorem puncturedDisk_loop_homotopic_refl_of_signed_real {ρ s : ℝ} {z : puncturedComplexDisk ρ}
    (p : Path z z) (hp : ∀ t, 0 < s * (p t).val.re) : p.Homotopic (Path.refl z) := by
  have hz : z.val ∈ signedHalfDisk ρ s := ⟨z.property.1, p.source ▸ hp 0⟩
  let x : signedHalfDisk ρ s := ⟨z.val, hz⟩
  let Q : Path x x :=
    { toFun := fun t => ⟨(p t).val, (p t).property.1, hp t⟩
      continuous_toFun := (continuous_subtype_val.comp p.continuous).subtype_mk _
      source' := Subtype.ext (congrArg (fun w : puncturedComplexDisk ρ => w.val) p.source)
      target' := Subtype.ext (congrArg (fun w : puncturedComplexDisk ρ => w.val) p.target) }
  letI : ContractibleSpace (signedHalfDisk ρ s) := (signedHalfDisk_convex ρ s).contractibleSpace ⟨z.val, hz⟩
  let f := signedHalfDiskInclusion ρ s
  have h := (SimplyConnectedSpace.paths_homotopic Q (Path.refl x)).map f
  have hf : Q.map f.continuous = p := DFunLike.ext _ _ fun _ => rfl
  have hRefl : (Path.refl x).map f.continuous = Path.refl z := DFunLike.ext _ _ fun _ => rfl
  rwa [hf, hRefl] at h

/-- A punctured-bidisk loop whose second coordinate stays in a half-plane
represents just the meridian in its first coordinate. -/
theorem puncturedBidisk_loop_eq_first_coordinate {ρ s : ℝ}
    {z : puncturedComplexDisk ρ × puncturedComplexDisk ρ}
    (p : Path z z) (hp : ∀ t, 0 < s * (p t).2.val.re) :
    mk p = prod (projLeft (mk p)) (refl z.2) := by
  have h : projRight (mk p) = refl z.2 := by
    rw [projRight, ← mk_map, ← mk_refl]
    exact Path.Homotopic.Quotient.eq.mpr
      (puncturedDisk_loop_homotopic_refl_of_signed_real (p.map continuous_snd) hp)
  rw [← h, prod_projLeft_projRight]

end

end Uniruledness.AbelianCover
