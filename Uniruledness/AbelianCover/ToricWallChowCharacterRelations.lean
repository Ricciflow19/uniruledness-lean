import Uniruledness.AbelianCover.ToricRaySurfacePrincipalCycle
import Uniruledness.AbelianCover.ToricCurveChowWallGeneration

/-!
# Relations of the invariant wall classes from genuine principal surface cycles
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA Classical
open scoped BigOperators

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

/-- The Chow class of a genuine invariant wall curve. -/
def toricWallChowClass (w : WallIndex) : ToricCurveChowGroup K :=
  toricCurveChowClass K (toricIntegralCurveCycle K (toricIntegralWallCurve K w))

/-- The concrete sum of fundamental wall cycles with the coefficients
of one ray character relation. -/
def toricWallCharacterCycle (a : Fin 6) (m : Character) : toricGeometricCurveCycles K :=
  ∑ w : WallIndex, rayWallCharacterCoefficient a m w • toricIntegralCurveCycle K (toricIntegralWallCurve K w)

theorem toricWallCharacterCycle_apply (a : Fin 6) (m : Character) (y : toricScheme K) :
    (toricWallCharacterCycle K a m).val y =
      ∑ w : WallIndex, if y = (toricIntegralWallCurve K w).genericImage K
        then rayWallCharacterCoefficient a m w else 0 := by
  let e : toricGeometricCurveCycles K →+ ℤ := {
    toFun := fun D => D.val y
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
  change e (∑ w : WallIndex, rayWallCharacterCoefficient a m w •
    toricIntegralCurveCycle K (toricIntegralWallCurve K w)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [map_zsmul]
  change rayWallCharacterCoefficient a m w •
    (toricIntegralCurveCycle K (toricIntegralWallCurve K w)).val y = _
  rw [toricIntegralCurveCycle_apply]
  split <;> simp

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- The actual pushed principal character divisor on a genuine ray
surface is precisely the corresponding sum of fundamental wall cycles. -/
theorem raySurfaceCharacterPrincipalCycle_eq_wallCharacterCycle
    (S : ToricIntegralClosedSurface K) (a : Fin 6)
    (hS : Set.range S.inclusion = rayBoundarySet K a)
    (J : Ideal (ChartRing K {a}))
    (l₀ : Spec (CommRingCat.of (ChartRing K {a} ⧸ J)) ⟶ S.toScheme)
    [Nonempty (Spec (CommRingCat.of (ChartRing K {a} ⧸ J)))] [IsOpenImmersion l₀]
    (h₀ : l₀ ≫ S.inclusion = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫
      toricFaceInclusion K (rayFanFace a))
    (m : characterMonoid ({a} : Finset (Fin 6))) (hm : rayPairing a m = 0) :
    toricSurfacePrincipalCycle K S (raySurfaceCharacterFunction K S a J l₀ m) =
      (toricWallCharacterCycle K a m).val := by
  apply Function.locallyFinsuppWithin.ext
  intro y
  rw [toricWallCharacterCycle_apply]
  by_cases h : ∃ w : WallIndex, y = (toricIntegralWallCurve K w).genericImage K
  · obtain ⟨w,rfl⟩ := h
    rw [raySurfaceCharacterPrincipalCycle_apply_wall K S a hS J l₀ h₀ m hm w]
    rw [Finset.sum_eq_single w]
    · simp
    · intro t ht hne
      have hne' : (toricIntegralWallCurve K w).genericImage K ≠
          (toricIntegralWallCurve K t).genericImage K :=
        fun he => hne ((toricWallGenericImage_injective K he).symm)
      simp [hne']
    · simp
  · have hZero : toricSurfacePrincipalCycle K S (raySurfaceCharacterFunction K S a J l₀ m) y = 0 := by
      by_contra hy
      obtain ⟨w,hw,_⟩ := raySurfaceCharacterPrincipalCycle_support K S a hS J l₀ h₀ m hm y hy
      exact h ⟨w,hw⟩
    rw [hZero]
    symm
    apply Finset.sum_eq_zero
    intro w _
    exact if_neg (fun h' => h ⟨w,h'⟩)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
/-- Every fan character relation on a ray is an actual rational
equivalence in the full geometric Chow group of one-cycles. -/
theorem toricWallChowCharacterRelation (a : Fin 6) (m : Character) (hm : rayPairing a m = 0) :
    ∑ w : WallIndex, rayWallCharacterCoefficient a m w • toricWallChowClass K w = 0 := by
  let M : characterMonoid ({a} : Finset (Fin 6)) := ⟨m,by
    intro b hb
    rw [Finset.mem_singleton.mp hb,hm]⟩
  obtain ⟨j,hj⟩ := exists_maximalChart_ray a
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hj
  let a := chartFacet j k
  obtain ⟨S,l,hl,hComp,hRange,hS⟩ := exists_toricRaySurfaceAffineChart K j k
  obtain ⟨J,l₀,hNonempty,hOpen,h₀⟩ := exists_toricRaySurfaceFaceChart K S a hS
  letI := hNonempty
  letI := hOpen
  let v := raySurfaceCharacterFunction K S a J l₀ M
  have h := raySurfaceCharacterPrincipalCycle_eq_wallCharacterCycle K S a hS J l₀ h₀ M hm
  let P : toricGeometricCurveCycles K :=
    ⟨toricSurfacePrincipalCycle K S v,toricSurfacePrincipalCycle_mem_curveCycles K S v⟩
  have he : P = toricWallCharacterCycle K a m := Subtype.ext h
  have hZero := toricSurfacePrincipalCycle_chowClass_zero K S v
  change toricCurveChowClass K P = 0 at hZero
  rw [he,toricWallCharacterCycle,map_sum] at hZero
  simp only [map_zsmul,toricWallChowClass] at hZero ⊢
  exact hZero

end

end Uniruledness.AbelianCover
