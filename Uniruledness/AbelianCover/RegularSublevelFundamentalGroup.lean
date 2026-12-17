import Uniruledness.AbelianCover.RegularSublevelDeformationRetraction
import Uniruledness.AbelianCover.FundamentalGroupProductModels

/-! Inclusion through a compact band of regular heights
induces an isomorphism of the sublevel fundamental groups. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- The inclusion of a lower sublevel into a higher one. -/
def heightSublevelInclusion (f : M → ℝ) {a b : ℝ} (h : a ≤ b) :
    C(f ⁻¹' Iic a, f ⁻¹' Iic b) :=
  ⟨fun x => ⟨x.val, x.property.trans h⟩, continuous_subtype_val.subtype_mk _⟩

/-- Sublevel inclusions compose with the same ambient
point value, independent of the intermediate height. -/
theorem fundamentalGroup_sublevelInclusion_comp
    (f : M → ℝ) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (o : f ⁻¹' Iic a) :
    (FundamentalGroup.map (heightSublevelInclusion f hbc) (heightSublevelInclusion f hab o)).comp
      (FundamentalGroup.map (heightSublevelInclusion f hab) o) =
        FundamentalGroup.map (heightSublevelInclusion f (hab.trans hbc)) o := by
  rw [← fundamentalGroup_map_comp']
  rfl

/-- Through a compact band with no critical point, the
sublevel inclusion itself induces the fundamental group
isomorphism at any basepoint of the lower sublevel. -/
theorem fundamentalGroup_sublevelInclusion_bijective_of_regular_band
    (f : M → ℝ) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    {l u a b : ℝ} (ha : a ∈ Ioo l u) (hb : b ∈ Ioo l u) (hab : a ≤ b)
    (hK : IsCompact (f ⁻¹' Icc l u))
    (hRegular : ∀ x, f x ∈ Icc l u → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x ≠ 0)
    (o : f ⁻¹' Iic a) :
    Bijective (FundamentalGroup.map (heightSublevelInclusion f hab) o) := by
  let L := f ⁻¹' Iic a
  let U := f ⁻¹' Iic b
  let j := heightSublevelInclusion f hab
  obtain ⟨r, ⟨H⟩⟩ := exists_compactRegularBand_sublevel_deformation_retraction f hf ha hb hab hK hRegular
  have hFix : r.comp j = ContinuousMap.id L := by
    apply ContinuousMap.ext
    intro v
    have he := H.fst_eq_snd (show j v ∈ Subtype.val ⁻¹' L from v.property)
    apply Subtype.ext
    exact congrArg (fun z : U => z.val) he.symm
  let D : ContinuousMap.HomotopyEquiv L U :=
    ⟨j, r, hFix.symm ▸ ContinuousMap.Homotopic.refl _, ⟨H.toHomotopy.symm⟩⟩
  exact fundamentalGroup_map_bijective_of_homotopyEquiv D o

end

end Uniruledness.AbelianCover
