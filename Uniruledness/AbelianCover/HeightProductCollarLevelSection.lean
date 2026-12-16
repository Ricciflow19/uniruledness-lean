import Uniruledness.AbelianCover.MorseBandFromBordism

/-! The parametrization of the central slice of a regular
level collar, with values in a compact height band. -/

namespace Uniruledness.AbelianCover

open Set
open scoped ContDiff Manifold

noncomputable section

variable {E F H K W P : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace W] [TopologicalSpace P]
  [ChartedSpace H W] [ChartedSpace K P]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {f : W → ℝ} {a l u : ℝ}

/-- The marking of the central level of a collar as a map
into a closed height band containing that level. -/
def HeightProductCollar.levelSectionInBand (C : HeightProductCollar I J (P := P) f a)
    (ha : a ∈ Icc l u) : C(P, ↥(f ⁻¹' Icc l u)) := by
  let e (p : P) := C.identify (p, ⟨a, C.level_mem⟩)
  have he : Continuous e := C.identify.continuous.comp (continuous_id.prodMk continuous_const)
  have hBand (p : P) : (e p).val ∈ f ⁻¹' Icc l u := by
    change f (e p).val ∈ Icc l u
    rw [show f (e p).val = a from C.height_eq _]
    exact ha
  exact ⟨fun p => ⟨(e p).val, hBand p⟩, (continuous_subtype_val.comp he).subtype_mk _⟩

end

end Uniruledness.AbelianCover
