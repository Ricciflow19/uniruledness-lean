import Uniruledness.AbelianCover.FermatCurvePowers
import Uniruledness.AbelianCover.FermatProjectiveComplexCharts
import Uniruledness.AbelianCover.FermatProjectivePointClassification
import Uniruledness.AbelianCover.NormalizationCompactComplexPoints

/-!
# Identifying the translation models with actual Fermat scheme points
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits Set Uniruledness.AppendixA
open scoped BigOperators LinearAlgebra.Projectivization

noncomputable section

private abbrev C := Spec (CommRingCat.of ℂ)
private abbrev E := fermatProjectiveComplexCurve
private abbrev j := projectiveHypersurfaceInclusion (fermatPlaneEquation_homogeneous ℂ)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The ordinary Fermat equation is exactly the complex point set of
the actual closed projective Fermat cubic. -/
theorem fermatProjectiveComplexCurve_eq_image :
    fermatProjectiveComplexCurve = projectiveComplexPointImage (Fin 3) j := by
  ext q
  constructor
  · intro hq
    change (∑ i, q.rep i ^ 3) = 0 at hq
    have hNZ : ∃ i, q.rep i ≠ 0 := by
      by_contra! h
      exact q.rep_ne_zero (funext h)
    obtain ⟨i, hi⟩ := hNZ
    refine ⟨fermatFieldChartPoint ℂ q.rep hq i hi, ?_⟩
    rw [fermatFieldChartPoint_comp_inclusion]
    have h := complexProjectiveSchemePoint_mk (Fin 3) q.rep q.rep_ne_zero hi
    rw [Projectivization.mk_rep] at h
    exact h.symm
  · rintro ⟨x, hx⟩
    have hxC : x ≫ fermatPlaneCurveMap ℂ = 𝟙 C := by
      change x ≫ (j ≫ polynomialProjectiveStructureMap (Fin 3) ℂ) = _
      rw [← Category.assoc, hx]
      exact complexProjectiveSchemePoint_over_ground (Fin 3) q
    obtain ⟨w, hw, i, hi, _, hxw⟩ := exists_fermatFieldChartPoint_eq ℂ x hxC
    have hw₀ : w ≠ 0 := fun hz => hi (congrFun hz i)
    let r := Projectivization.mk ℂ w hw₀
    have hPoint : complexProjectiveSchemePoint (Fin 3) r = complexProjectiveSchemePoint (Fin 3) q := by
      rw [complexProjectiveSchemePoint_mk (Fin 3) w hw₀ hi,
        ← fermatFieldChartPoint_comp_inclusion ℂ w hw i hi, hxw, hx]
    have hr : r = q := (complexProjectiveSchemePointsEquiv (Fin 3)).injective (Subtype.ext hPoint)
    obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff ℂ r.rep w r.rep_ne_zero hw₀).mp
      (Projectivization.mk_rep r)
    have hScale (a : Fin 3) : r.rep a = (u : ℂ) * w a := (congrFun hu a).symm
    change (∑ a, q.rep a ^ 3) = 0
    rw [← hr]
    simp_rw [hScale, mul_pow, ← Finset.mul_sum, hw, mul_zero]

instance fermatProjectiveComplexCurve_compactSpace : CompactSpace E := by
  apply isCompact_iff_compactSpace.mp
  change IsCompact fermatProjectiveComplexCurve
  rw [fermatProjectiveComplexCurve_eq_image]
  exact projectiveComplexPointImage_isCompact (Fin 3) j

/-- Complex-valued scheme morphisms of the Fermat cubic identify with
the points used in its translation charts. -/
def fermatPlaneComplexPointEquiv : complexSchemePoints (fermatPlaneCurveMap ℂ) ≃ E :=
  (projectiveComplexPointImageEquiv (Fin 3) (fermatPlaneCurveMap ℂ) j rfl).trans
    (Homeomorph.setCongr fermatProjectiveComplexCurve_eq_image.symm).toEquiv

private def complexSchemePoints_pullbackEquiv {X Y : Scheme.{0}} (f : X ⟶ C) (g : Y ⟶ C) :
    complexSchemePoints (pullback.fst f g ≫ f) ≃ complexSchemePoints f × complexSchemePoints g where
  toFun x := ⟨⟨x.val ≫ pullback.fst f g, by rw [Category.assoc]; exact x.property⟩,
    ⟨x.val ≫ pullback.snd f g, by rw [Category.assoc, ← pullback.condition]; exact x.property⟩⟩
  invFun x :=
    ⟨pullback.lift x.1.val x.2.val (x.1.property.trans x.2.property.symm), by
      rw [← Category.assoc, pullback.lift_fst]
      exact x.1.property⟩
  left_inv x := by
    apply Subtype.ext
    apply pullback.hom_ext <;> simp
  right_inv x := by
    apply Prod.ext <;> apply Subtype.ext <;> simp

private def fermatFunctionsSuccEquiv (m : ℕ) : (Fin (m + 1) → E) ≃ (Fin m → E) × E where
  toFun f := (fun i => f i.castSucc, f (Fin.last m))
  invFun x := Fin.snoc x.1 x.2
  left_inv f := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  right_inv x := by
    apply Prod.ext
    · funext i
      simp
    · simp

/-- The complex points of the algebraic Fermat power are the product
points used in the finite translation atlas. -/
def fermatPowerComplexPointEquiv (m : ℕ) : complexSchemePoints (fermatPowerMap ℂ m) ≃ (Fin (m + 1) → E) := by
  induction m with
  | zero =>
      let e : E ≃ (Fin 1 → E) :=
        { toFun := fun p _ => p
          invFun := fun p => p 0
          left_inv := fun _ => rfl
          right_inv := by
            intro p
            funext i
            rw [Fin.eq_zero i] }
      exact fermatPlaneComplexPointEquiv.trans e
  | succ m ih =>
      let f := fermatPowerMap ℂ m
      let g := fermatPlaneCurveMap ℂ
      change complexSchemePoints (pullback.fst f g ≫ f) ≃ (Fin (m + 1 + 1) → E)
      exact ((complexSchemePoints_pullbackEquiv f g).trans (Equiv.prodCongr ih fermatPlaneComplexPointEquiv)).trans
        (fermatFunctionsSuccEquiv (m + 1)).symm

end

end Uniruledness.AbelianCover
