import Uniruledness.AbelianCover.NormalizationRealIncidenceEquation

/-!
# Compact real incidence deformation from the normalization to the toric base
-/

namespace Uniruledness.AbelianCover

open Set Topology AlgebraicGeometry Uniruledness.AppendixA
open scoped LinearAlgebra.Projectivization

noncomputable section

private abbrev R := ↥toricRealPoints
private abbrev Z := ↥normalizationComplexPoints
private abbrev F := ↥normalizationRealPoints
private abbrev P := ↥(realProjectivePoints (Fin 4))
private abbrev U := Fin 3 → ℝ
private abbrev B := Fin 4 → ℝ
private abbrev T := ↥(Set.Icc (0 : ℝ) 1)

local instance : T2Space (ℙ ℂ (ToricHomogeneousIndex → ℂ)) := complexProjectivization_t2Space ToricHomogeneousIndex
local instance : T2Space (ℙ ℂ (Fin 4 → ℂ)) := complexProjectivization_t2Space (Fin 4)

/-- The compact total solution space of the projective interpolation. -/
def normalizationRealIncidence : Set (T × (R × P)) :=
  {p | realProjectiveCubicMap p.1 p.2.2 = toricRealBranchProjectiveMap p.2.1}

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
theorem normalizationRealIncidence_isClosed : IsClosed normalizationRealIncidence := by
  let f (p : T × (R × P)) : T × P := (p.1, p.2.2)
  let g (p : T × (R × P)) : R := p.2.1
  have hf : Continuous f := continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have hg : Continuous g := continuous_fst.comp continuous_snd
  let h (p : T × P) : P := realProjectiveCubicMap p.1 p.2
  have hC : Continuous h := realProjectiveCubicMap_continuous (I := Fin 4)
  have hF : Continuous (h ∘ f) := hC.comp hf
  have hG : Continuous (toricRealBranchProjectiveMap ∘ g) := toricRealBranchProjectiveMap_continuous.comp hg
  change IsClosed {p : T × (R × P) | (h ∘ f) p = (toricRealBranchProjectiveMap ∘ g) p}
  exact isClosed_eq hF hG

instance normalizationRealIncidence_compactSpace : CompactSpace normalizationRealIncidence := by
  letI : CompactSpace toricComplexPoints :=
    normalizationComplexProjection_surjective.compactSpace normalizationComplexProjection_continuous
  letI : CompactSpace R := isCompact_iff_compactSpace.mp toricRealPoints_isClosed.isCompact
  letI : CompactSpace T := isCompact_iff_compactSpace.mp isCompact_Icc
  exact isCompact_iff_compactSpace.mp normalizationRealIncidence_isClosed.isCompact

/-- The two endpoint solution spaces with their actual inherited topologies. -/
def normalizationRealIncidenceEndpoint (t : T) : Set (R × P) :=
  {p | realProjectiveCubicMap t p.2 = toricRealBranchProjectiveMap p.1}

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
theorem normalizationRealEndpoint_isClosed (t : T) : IsClosed (normalizationRealIncidenceEndpoint t) := by
  let f (p : R × P) : T × P := (t, p.2)
  have hf : Continuous f := continuous_const.prodMk continuous_snd
  let h (p : T × P) : P := realProjectiveCubicMap p.1 p.2
  have hC : Continuous h := realProjectiveCubicMap_continuous (I := Fin 4)
  have hF : Continuous (h ∘ f) := hC.comp hf
  have hG : Continuous (toricRealBranchProjectiveMap ∘ (Prod.fst : R × P → R)) := toricRealBranchProjectiveMap_continuous.comp continuous_fst
  change IsClosed {p : R × P | (h ∘ f) p = (toricRealBranchProjectiveMap ∘ Prod.fst) p}
  exact isClosed_eq hF hG


end

end Uniruledness.AbelianCover
