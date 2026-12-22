import Uniruledness.AbelianCover.NormalizationWeilPrincipalPushforward
import Uniruledness.AppendixA.CartierWeilComparison

/-!
# Pullback and pushforward of rational Cartier equations in the normalization
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order TopologicalSpace Uniruledness.AppendixA
open scoped BigOperators

universe u v

noncomputable section

variable (X : Scheme.{u}) [IsIntegral X] (L : Type u) [Field L]
variable [Algebra X.functionField L] [FiniteDimensional X.functionField L]
variable (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U)

private abbrev Z := fieldNormalization X L
private abbrev p := fieldNormalizationMap X L

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The pullback of rational Cartier equations under the normalization map. -/
def normalizationCartierPullback {I : Type v} (D : RationalCartierEquations X I) :
    RationalCartierEquations (Z X L) I := by
  let f := p X L
  let F := X.functionField
  let G := (Z X L).functionField
  let e := fieldNormalizationFunctionFieldEquiv X L U hU
  let g : F →+* G := e.symm.toRingHom.comp (algebraMap F L)
  have hc : (⨆ i, f ⁻¹ᵁ D.opens i) = ⊤ := by
    apply top_unique
    intro y _
    have hy : f y ∈ ⨆ i, D.opens i := by rw [D.cover]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hy
    exact Opens.mem_iSup.mpr ⟨i, hi⟩
  refine {
    opens := fun i => f ⁻¹ᵁ D.opens i
    cover := hc
    equation := fun i => Units.map g.toMonoidHom (D.equation i)
    unit_ratio := ?_ }
  intro i j y hi hj
  obtain ⟨a, ha⟩ := D.unit_ratio i j (f y) hi hj
  let S := X.presheaf.stalk (f y)
  let T := (Z X L).presheaf.stalk y
  refine ⟨Units.map (f.stalkMap y).hom.toMonoidHom a, ?_⟩
  apply e.injective
  change e (algebraMap T G (f.stalkMap y a)) =
    e (g (D.equation i : F) / g (D.equation j : F))
  obtain ⟨_, ⟨V, hV, rfl⟩, hy, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f y)) isOpen_univ
  letI : Nonempty V := ⟨⟨f y, hy⟩⟩
  have he := fieldNormalizationFunctionFieldEquiv_eq X L U V hU hV
  have hLocal := fieldNormalizationFunctionFieldEquiv_stalkMap X L V hV y hy (a : S)
  rw [← he] at hLocal
  change e (algebraMap T G (f.stalkMap y a)) = algebraMap F L (algebraMap S F a) at hLocal
  rw [hLocal, ha, map_div₀, map_div₀]
  change algebraMap F L (D.equation i : F) / algebraMap F L (D.equation j : F) =
    e (e.symm (algebraMap F L (D.equation i : F))) / e (e.symm (algebraMap F L (D.equation j : F)))
  simp only [RingEquiv.apply_symm_apply]

variable [CharZero X.functionField] [IsNoetherian X] [IsNoetherian (Z X L)] [CompactSpace (Z X L)]

set_option maxRecDepth 5120 in
set_option maxHeartbeats 18500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The pushforward of a pulled-back Cartier divisor is its degree multiple. -/
theorem normalizationWeilCyclePushforward_cartierPullback
    (hDVR : ∀ x : X, coheight x = 1 → IsDiscreteValuationRing (X.presheaf.stalk x))
    {I : Type v} [Finite I] (D : RationalCartierEquations X I) :
    weilCyclePushforward (p X L) (normalizationCartierPullback X L U hU D).toWeilDivisor =
      Module.finrank X.functionField L • D.toWeilDivisor := by
  let f := p X L
  let F := X.functionField
  let e := fieldNormalizationFunctionFieldEquiv X L U hU
  let E := normalizationCartierPullback X L U hU D
  let n := Module.finrank F L
  apply Subtype.ext
  ext x
  have hx : x ∈ ⨆ i, D.opens i := by rw [D.cover]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  let z := E.equation i
  have hNorm : Algebra.norm F (e z) = (D.equation i : F) ^ n := by
    letI : Module.Free F L := Module.Free.of_divisionRing F L
    change Algebra.norm F (e (e.symm (algebraMap F L (D.equation i : F)))) = _
    rw [RingEquiv.apply_symm_apply, Algebra.norm_algebraMap]
  have hp := normalizationWeilCyclePushforward_principal X L U hU hDVR z
  have hAt := congrArg (fun W : AlgebraicCycle.weilDivisors X ℤ => W.val x) hp
  change Scheme.ord (Algebra.norm F (e z)) x =
    ∑ᶠ y ∈ f ⁻¹' {x}, Scheme.ord (z : (Z X L).functionField) y *
      AlgebraicCycle.mapCoeff f coheight coheight y at hAt
  change (∑ᶠ y ∈ f ⁻¹' {x}, E.toCycle y * AlgebraicCycle.mapCoeff f coheight coheight y) =
    (n : ℤ) * D.toCycle x
  calc
    _ = ∑ᶠ y ∈ f ⁻¹' {x}, Scheme.ord (z : (Z X L).functionField) y *
        AlgebraicCycle.mapCoeff f coheight coheight y := by
      apply finsum_mem_congr rfl
      intro y hy
      have hxy : f y = x := Set.mem_singleton_iff.mp hy
      have hyi : y ∈ E.opens i := by change f y ∈ D.opens i; rw [hxy]; exact hi
      rw [E.toCycle_apply hyi]
    _ = Scheme.ord (Algebra.norm F (e z)) x := hAt.symm
    _ = _ := by rw [hNorm, Scheme.ord_pow, D.toCycle_apply hi]

end

end Uniruledness.AbelianCover
