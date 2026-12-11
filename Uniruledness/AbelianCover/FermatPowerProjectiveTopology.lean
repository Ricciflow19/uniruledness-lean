import Uniruledness.AbelianCover.ComplexProjectivePullbackTopology
import Uniruledness.AbelianCover.ComplexSegrePointImageHomeomorph
import Uniruledness.AbelianCover.FermatPowerComplexPoints

/-!
# Projective topological models compatible with the Fermat power
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits Set Topology Uniruledness.AppendixA

noncomputable section

private abbrev C := Spec (CommRingCat.of ℂ)
private abbrev E := fermatProjectiveComplexCurve

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The product admits a closed projective embedding whose complex
point space is homeomorphic to the product of the two factor spaces. -/
theorem exists_complexProjectiveProductPointModel
    {X Y : Scheme.{0}} {I J : Type}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Nonempty I] [Nonempty J]
    (x : X ⟶ C) (y : Y ⟶ C)
    (i : X ⟶ polynomialProjectiveSpace I ℂ) (j : Y ⟶ polynomialProjectiveSpace J ℂ)
    [IsClosedImmersion i] [IsClosedImmersion j]
    (hi : i ≫ polynomialProjectiveStructureMap I ℂ = x)
    (hj : j ≫ polynomialProjectiveStructureMap J ℂ = y) :
    ∃ k : pullback x y ⟶ polynomialProjectiveSpace (I × J) ℂ,
      IsClosedImmersion k ∧
      k ≫ polynomialProjectiveStructureMap (I × J) ℂ = pullback.fst x y ≫ x ∧
      Nonempty (projectiveComplexPointImage (I × J) k ≃ₜ
        projectiveComplexPointImage I i × projectiveComplexPointImage J j) := by
  let a := polynomialProjectiveStructureMap I ℂ
  let b := polynomialProjectiveStructureMap J ℂ
  let M := complexProjectivePullbackMap x y i j hi hj
  letI : IsClosedImmersion M :=
    MorphismProperty.pullbackMap (P := @IsClosedImmersion)
      (inferInstance : IsClosedImmersion i) (inferInstance : IsClosedImmersion j) hi.symm hj.symm
  obtain ⟨s, hsGround, hsChart⟩ := segreProjective_exists ℂ
    (Classical.choice ‹Nonempty I›) (Classical.choice ‹Nonempty J›)
  letI : IsClosedImmersion s := segreProjective_isClosedImmersion ℂ s hsChart
  refine ⟨M ≫ s, inferInstance, ?_, ⟨?_⟩⟩
  · have hM : M ≫ pullback.fst a b = pullback.fst x y ≫ i := by
      simp only [M, complexProjectivePullbackMap, pullback.map_fst, a, b]
    rw [Category.assoc, hsGround, ← Category.assoc M, hM, Category.assoc, hi]
  · exact (complexSegrePointImageHomeomorph M s hsGround hsChart).symm.trans
      (complexProjectivePullbackPointHomeomorph x y i j hi hj)

private def fermatSingletonHomeomorph : E ≃ₜ (Fin 1 → E) where
  toFun p _ := p
  invFun f := f 0
  left_inv _ := rfl
  right_inv f := by
    funext i
    rw [Fin.eq_zero i]
  continuous_toFun := continuous_pi fun _ => continuous_id
  continuous_invFun := continuous_apply 0

private def fermatAppendHomeomorph (m : ℕ) : ((Fin m → E) × E) ≃ₜ (Fin (m + 1) → E) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (fun i => f i.castSucc, f (Fin.last m))
  left_inv p := by
    apply Prod.ext
    · funext i
      simp
    · simp
  right_inv f := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  continuous_toFun := by
    apply continuous_pi
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using (continuous_snd : Continuous (Prod.snd : (Fin m → E) × E → E))
    · simp only [Fin.snoc_castSucc]
      change Continuous ((fun p : Fin m → E => p j) ∘ Prod.fst)
      exact (continuous_apply j).comp continuous_fst
  continuous_invFun := (continuous_pi fun i => continuous_apply i.castSucc).prodMk
    (continuous_apply (Fin.last m))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 23000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual projective scheme of an arbitrary Fermat power has a
compatible projective embedding with the translation model topology. -/
theorem fermatPower_has_analyticProjectiveModel (m : ℕ) :
    ∃ (I : Type) (f : Fintype I) (d : DecidableEq I) (_ : Nonempty I),
      letI := f
      letI := d
      ∃ j : fermatPower ℂ m ⟶ polynomialProjectiveSpace I ℂ, IsClosedImmersion j ∧
        j ≫ polynomialProjectiveStructureMap I ℂ = fermatPowerMap ℂ m ∧
        Nonempty (projectiveComplexPointImage I j ≃ₜ (Fin (m + 1) → E)) := by
  let j := projectiveHypersurfaceInclusion (fermatPlaneEquation_homogeneous ℂ)
  have hj : j ≫ polynomialProjectiveStructureMap (Fin 3) ℂ = fermatPlaneCurveMap ℂ := rfl
  have hE : projectiveComplexPointImage (Fin 3) j ≃ₜ E :=
    Homeomorph.setCongr fermatProjectiveComplexCurve_eq_image.symm
  induction m with
  | zero =>
      refine ⟨Fin 3, inferInstance, inferInstance, inferInstance, j, inferInstance, hj, ⟨?_⟩⟩
      exact hE.trans fermatSingletonHomeomorph
  | succ m ih =>
      obtain ⟨I, f, d, n, i, hI, hi, ⟨H⟩⟩ := ih
      letI : Fintype I := f
      letI : DecidableEq I := d
      letI : Nonempty I := n
      letI : IsClosedImmersion i := hI
      obtain ⟨k, hK, hk, ⟨K⟩⟩ := exists_complexProjectiveProductPointModel
        (fermatPowerMap ℂ m) (fermatPlaneCurveMap ℂ) i j hi hj
      refine ⟨I × Fin 3, inferInstance, inferInstance, inferInstance, k, hK, hk, ⟨?_⟩⟩
      exact (K.trans (H.prodCongr hE)).trans (fermatAppendHomeomorph (m + 1))

end

end Uniruledness.AbelianCover
