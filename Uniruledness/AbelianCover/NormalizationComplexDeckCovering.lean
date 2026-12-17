import Uniruledness.AbelianCover.CoveringFundamentalGroup
import Uniruledness.AbelianCover.NormalizationComplexDeckAction
import Uniruledness.AbelianCover.NormalizationComplexMonodromy

/-!
# The ordinary unramified cover as a quotient by its deck group
-/

namespace Uniruledness.AbelianCover

open Set Topology

noncomputable section

private abbrev G := NormalizationComplexDeckGroup
private abbrev X := ToricUnramifiedComplexPoints
private abbrev Y := NormalizationUnramifiedComplexPoints
private abbrev f := normalizationUnramifiedComplexProjection

instance normalizationUnramifiedComplexDeckMulAction : MulAction G Y where
  smul g q := ⟨g • q.val, by
    change normalizationComplexProjection (g • q.val) ∈ toricComplexBranchComplement
    rw [normalizationComplexDeck_proj]
    exact q.property⟩
  one_smul q := Subtype.ext (one_smul G q.val)
  mul_smul g h q := Subtype.ext (mul_smul g h q.val)

private theorem projection_smul (g : G) (q : Y) : f (g • q) = f q :=
  Subtype.ext (normalizationComplexDeck_proj g q.val)

instance normalizationUnramifiedComplexDeckContinuousConstSMul : ContinuousConstSMul G Y where
  continuous_const_smul g := ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _

instance normalizationUnramifiedComplexDeckIsCancelSMul : IsCancelSMul G Y where
  left_cancel' g x y h := by
    have h' := congrArg (fun q : Y => g⁻¹ • q) h
    simpa only [← mul_smul, inv_mul_cancel, one_smul] using h'
  right_cancel' g h q hh := by
    have hFix : (h⁻¹ * g) • q = q := by rw [mul_smul, hh, ← mul_smul, inv_mul_cancel, one_smul]
    have hOne := normalizationComplexDeck_eq_one_of_smul_eq_self (h⁻¹ * g) q.val q.property
      (congrArg Subtype.val hFix)
    have h' := congrArg (fun k : G => h * k) hOne
    simpa only [← mul_assoc, mul_inv_cancel, one_mul, mul_one] using h'

theorem normalizationComplexDeckGroup_card : Nat.card G = 27 := by
  let ζ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hζ : IsPrimitiveRoot ζ 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  change Nat.card (Fin 3 → rootsOfUnity 3 ℂ) = 27
  rw [Nat.card_fun, Nat.card_fin, hζ.card_rootsOfUnity]
  decide

private theorem projection_surjective : Function.Surjective f := by
  intro y
  obtain ⟨q, hq⟩ := normalizationComplexProjection_surjective y.val
  have h : normalizationComplexProjection q ∈ toricComplexBranchComplement := by rw [hq]; exact y.property
  exact ⟨⟨q, h⟩, Subtype.ext hq⟩

private theorem projection_eq_iff_orbit {q r : Y} : f q = f r ↔ q ∈ MulAction.orbit G r := by
  constructor
  · intro h
    let S := f ⁻¹' {f r}
    let E (g : G) : S := ⟨g • r, projection_smul g r⟩
    have hE : Function.Injective E := by
      intro g k hEq
      exact IsCancelSMul.right_cancel g k r (congrArg Subtype.val hEq)
    have hCard : Nat.card S = 27 := normalizationUnramifiedComplexProjection_fiber_card (f r)
    letI : Finite S := Nat.finite_of_card_ne_zero (by rw [hCard]; decide)
    have hBij : Function.Bijective E := (Nat.bijective_iff_injective_and_card E).mpr
      ⟨hE, normalizationComplexDeckGroup_card.trans hCard.symm⟩
    obtain ⟨g, hg⟩ := hBij.surjective ⟨q, h⟩
    exact ⟨g, congrArg Subtype.val hg⟩
  · rintro ⟨g, rfl⟩
    exact projection_smul g r

/-- The restricted projection is the regular topological covering
with the product of the three groups of cube roots of unity. -/
theorem normalizationUnramifiedComplexProjection_isQuotientCoveringMap : IsQuotientCoveringMap f G :=
  (isQuotientCoveringMap_iff_isCoveringMap_and f G).mpr
    ⟨normalizationUnramifiedComplexProjection_isCoveringMap, projection_surjective,
      inferInstance, inferInstance, fun {_ _} => projection_eq_iff_orbit⟩

/-- The monodromy homomorphism from the base fundamental group to the deck group. -/
def normalizationUnramifiedComplexMonodromyHom (y : X) (q : f ⁻¹' {y}) : FundamentalGroup X y →* Gᵐᵒᵖ :=
  normalizationUnramifiedComplexProjection_isQuotientCoveringMap.fundamentalGroupToMulOpposite q

theorem normalizationUnramifiedComplexMonodromyHom_surjective (y : X) (q : f ⁻¹' {y}) :
    Function.Surjective (normalizationUnramifiedComplexMonodromyHom y q) := by
  letI : PathConnectedSpace Y := isPathConnected_iff_pathConnectedSpace.mp normalizationComplexUnramified_isPathConnected
  exact normalizationUnramifiedComplexProjection_isQuotientCoveringMap.fundamentalGroupToMulOpposite_surjective q

theorem normalizationUnramifiedComplexMonodromyHom_ker (y : X) (q : f ⁻¹' {y}) :
    (normalizationUnramifiedComplexMonodromyHom y q).ker =
      (FundamentalGroup.mapOfEq ⟨f, normalizationUnramifiedComplexProjection_isCoveringMap.continuous⟩ q.property).range :=
  (normalizationUnramifiedComplexProjection_isQuotientCoveringMap.ker_fundamentalGroupToMulOpposite q).trans
    (normalizationUnramifiedComplexProjection_isQuotientCoveringMap.ker_monodromyPerm q)

set_option maxHeartbeats 12000000 in
/-- The fundamental group of the unramified normalization is identified
with the kernel of the base monodromy homomorphism. -/
def normalizationUnramifiedFundamentalGroupEquivMonodromyKernel (q : Y) :
    FundamentalGroup Y q ≃* (normalizationUnramifiedComplexMonodromyHom (f q) ⟨q, rfl⟩).ker := by
  let cov := normalizationUnramifiedComplexProjection_isCoveringMap
  let fC : C(Y, X) := ⟨f, cov.continuous⟩
  let m := FundamentalGroup.map fC q
  let K := (normalizationUnramifiedComplexMonodromyHom (f q) ⟨q, rfl⟩).ker
  have hMap : FundamentalGroup.mapOfEq fC (rfl : f q = f q) = m := by
    ext γ
    rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
    rfl
  have hK : K = m.range := (normalizationUnramifiedComplexMonodromyHom_ker (f q) ⟨q, rfl⟩).trans
    (congrArg MonoidHom.range hMap)
  let j : FundamentalGroup Y q →* K :=
    { toFun := fun γ => ⟨m γ, by rw [hK]; exact ⟨γ, rfl⟩⟩
      map_one' := Subtype.ext m.map_one
      map_mul' := fun γ δ => Subtype.ext (m.map_mul γ δ) }
  apply MulEquiv.ofBijective j
  constructor
  · intro γ δ h
    exact coveringMap_fundamentalGroup_map_injective cov q (congrArg Subtype.val h)
  · intro γ
    have h : γ.val ∈ m.range := (congrArg (fun S : Subgroup (FundamentalGroup X (f q)) => γ.val ∈ S) hK).mp γ.property
    obtain ⟨δ, hd⟩ := h
    exact ⟨δ, Subtype.ext hd⟩

end

end Uniruledness.AbelianCover
