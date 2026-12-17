import Uniruledness.AbelianCover.SegreGenericCoordinates
import Uniruledness.AbelianCover.SegreProductCover
import Uniruledness.AbelianCover.SegreProjectiveChart
import Uniruledness.AbelianCover.SeparatedCoverGluing

/-!
# Gluing the projective Segre maps
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits Uniruledness.AppendixA

noncomputable section

universe u

variable {I J : Type u} [DecidableEq I] [DecidableEq J]
variable (K : Type u) [Field K]

private abbrev L := SegreCoordinateField K I J
private abbrev b (T : Type u) := polynomialProjectiveStructureMap T K

private def leftCoordinates (i : I) : L (I := I) (J := J) K := segreGenericCoordinate K (.inl i)
private def rightCoordinates (j : J) : L (I := I) (J := J) K := segreGenericCoordinate K (.inr j)

private theorem leftCoordinates_ne_zero (i : I) : leftCoordinates (J := J) K i ≠ 0 :=
  segreGenericCoordinate_ne_zero K (.inl i)

private theorem rightCoordinates_ne_zero (j : J) : rightCoordinates (I := I) K j ≠ 0 :=
  segreGenericCoordinate_ne_zero K (.inr j)

private def genericChart (i : I) (j : J) :
    Spec (CommRingCat.of (L (I := I) (J := J) K)) ⟶
      Spec (CommRingCat.of (MvPolynomial (SegreProductVariables i j) K)) :=
  Spec.map (CommRingCat.ofHom (segreGenericChartEvaluation K i j).toRingHom)

private theorem genericChart_dominant (i : I) (j : J) : IsDominant (genericChart K i j) := by
  constructor
  let f := (segreGenericChartEvaluation K i j).toRingHom
  change DenseRange (PrimeSpectrum.comap f)
  have hf : Function.Injective f := segreGenericChartEvaluation_injective K i j
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical, (RingHom.injective_iff_ker_eq_bot _).mp hf]
  exact bot_le

set_option backward.isDefEq.respectTransparency false in
private theorem genericChart_fst (i : I) (j : J) :
    genericChart K i j ≫ segreProductChartFst K i j =
      Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (fun a : SegreLeftVariables i =>
        leftCoordinates (J := J) K a.val / leftCoordinates K i)).toRingHom) := by
  let g := segreGenericChartEvaluation K i j
  let e : MvPolynomial (SegreLeftVariables i) K →ₐ[K] MvPolynomial (SegreProductVariables i j) K :=
    MvPolynomial.rename Sum.inl
  let f : MvPolynomial (SegreLeftVariables i) K →ₐ[K] L (I := I) (J := J) K :=
    MvPolynomial.aeval (fun a => leftCoordinates K a.val / leftCoordinates K i)
  have h : g.comp e = f := by
    apply MvPolynomial.algHom_ext
    intro a
    change g (MvPolynomial.rename Sum.inl (MvPolynomial.X a)) = f (MvPolynomial.X a)
    rw [MvPolynomial.rename_X]
    change (MvPolynomial.aeval _ (MvPolynomial.X (Sum.inl a))) = MvPolynomial.aeval _ (MvPolynomial.X a)
    rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X] <;> rfl
  change Spec.map (CommRingCat.ofHom g.toRingHom) ≫ Spec.map (CommRingCat.ofHom e.toRingHom) =
    Spec.map (CommRingCat.ofHom f.toRingHom)
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, show g.toRingHom.comp e.toRingHom = f.toRingHom from
    congrArg AlgHom.toRingHom h]

set_option backward.isDefEq.respectTransparency false in
private theorem genericChart_snd (i : I) (j : J) :
    genericChart K i j ≫ segreProductChartSnd K i j =
      Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (fun a : SegreRightVariables j =>
        rightCoordinates (I := I) K a.val / rightCoordinates K j)).toRingHom) := by
  let g := segreGenericChartEvaluation K i j
  let e : MvPolynomial (SegreRightVariables j) K →ₐ[K] MvPolynomial (SegreProductVariables i j) K :=
    MvPolynomial.rename Sum.inr
  let f : MvPolynomial (SegreRightVariables j) K →ₐ[K] L (I := I) (J := J) K :=
    MvPolynomial.aeval (fun a => rightCoordinates K a.val / rightCoordinates K j)
  have h : g.comp e = f := by
    apply MvPolynomial.algHom_ext
    intro a
    change g (MvPolynomial.rename Sum.inr (MvPolynomial.X a)) = f (MvPolynomial.X a)
    rw [MvPolynomial.rename_X]
    change (MvPolynomial.aeval _ (MvPolynomial.X (Sum.inr a))) = MvPolynomial.aeval _ (MvPolynomial.X a)
    rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X] <;> rfl
  change Spec.map (CommRingCat.ofHom g.toRingHom) ≫ Spec.map (CommRingCat.ofHom e.toRingHom) =
    Spec.map (CommRingCat.ofHom f.toRingHom)
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, show g.toRingHom.comp e.toRingHom = f.toRingHom from
    congrArg AlgHom.toRingHom h]

set_option backward.isDefEq.respectTransparency false in
private theorem segreProductChart_over (i : I) (j : J) :
    segreProductChartInclusion K i j ≫ pullback.fst (b K I) (b K J) ≫ b K I =
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : K →+* MvPolynomial (SegreProductVariables i j) K)) := by
  rw [← Category.assoc, segreProductChartInclusion_fst, Category.assoc,
    projectiveCoordinateInclusion_comp_structureMap, segreProductChartFst, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  exact MvPolynomial.rename_C _ _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 23000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Segre maps agree on the common dominant field point and glue
to the morphism of projective schemes. -/
theorem segreProjective_exists [Finite I] [Finite J] (i₀ : I) (j₀ : J) :
    ∃ f : SegreSource K I J ⟶ polynomialProjectiveSpace (I × J) K,
      f ≫ b K (I × J) = pullback.fst (b K I) (b K J) ≫ b K I ∧
      ∀ (i : I) (j : J), segreProductChartInclusion K i j ≫ f = segreProjectiveChartMap K i j := by
  let F := L (I := I) (J := J) K
  let X := SegreSource K I J
  let ℓ : I → F := leftCoordinates K
  let r : J → F := rightCoordinates K
  let x := polynomialProjectivePoint K ℓ (leftCoordinates_ne_zero K i₀)
  let y := polynomialProjectivePoint K r (rightCoordinates_ne_zero K j₀)
  have hX : x ≫ b K I = Spec.map (CommRingCat.ofHom (algebraMap K F)) :=
    polynomialProjectivePoint_comp_structureMap K ℓ (leftCoordinates_ne_zero K i₀)
  have hY : y ≫ b K J = Spec.map (CommRingCat.ofHom (algebraMap K F)) :=
    polynomialProjectivePoint_comp_structureMap K r (rightCoordinates_ne_zero K j₀)
  let d : Spec (CommRingCat.of F) ⟶ X := pullback.lift x y (hX.trans hY.symm)
  let w (p : I × J) := ℓ p.1 * r p.2
  have hw : w (i₀, j₀) ≠ 0 := mul_ne_zero (leftCoordinates_ne_zero K i₀) (rightCoordinates_ne_zero K j₀)
  let a := polynomialProjectivePoint K w hw
  let c := b K (I × J)
  let z := pullback.fst (b K I) (b K J) ≫ b K I
  let O := segreProductOpenCover K I J
  have hd (p : I × J) : genericChart K p.1 p.2 ≫ O.f p = d := by
    apply pullback.hom_ext
    · change (genericChart K p.1 p.2 ≫ segreProductChartInclusion K p.1 p.2) ≫
        pullback.fst (b K I) (b K J) = d ≫ pullback.fst (b K I) (b K J)
      rw [Category.assoc, segreProductChartInclusion_fst, ← Category.assoc, genericChart_fst,
        pullback.lift_fst]
      exact (polynomialProjectivePoint_eq_coordinateInclusion K ℓ
        (leftCoordinates_ne_zero K i₀) p.1 (leftCoordinates_ne_zero K p.1)).symm
    · change (genericChart K p.1 p.2 ≫ segreProductChartInclusion K p.1 p.2) ≫
        pullback.snd (b K I) (b K J) = d ≫ pullback.snd (b K I) (b K J)
      rw [Category.assoc, segreProductChartInclusion_snd, ← Category.assoc, genericChart_snd,
        pullback.lift_snd]
      exact (polynomialProjectivePoint_eq_coordinateInclusion K r
        (rightCoordinates_ne_zero K j₀) p.2 (rightCoordinates_ne_zero K p.2)).symm
  letI : IsDominant d := by
    constructor
    intro q
    obtain ⟨p, q', rfl⟩ := O.exists_eq q
    letI : IsDominant (genericChart K p.1 p.2) := genericChart_dominant K p.1 p.2
    have hMem := image_closure_subset_closure_image (O.f p).continuous
      (show O.f p q' ∈ (O.f p) '' closure (Set.range (genericChart K p.1 p.2)) from
        ⟨q', (genericChart K p.1 p.2).denseRange q', rfl⟩)
    rw [← Set.range_comp] at hMem
    change _ ∈ closure (Set.range (genericChart K p.1 p.2 ≫ O.f p)) at hMem
    rwa [hd p] at hMem
  letI : IsReduced X := (IsReduced.iff_of_openCover X O).mpr fun p => by
    change IsReduced (Spec (CommRingCat.of (MvPolynomial (SegreProductVariables p.1 p.2) K)))
    infer_instance
  letI : IsProper c := polynomialProjectiveStructureMap_isProper (I × J) K
  have hBase : d ≫ z = a ≫ c := by
    change d ≫ pullback.fst (b K I) (b K J) ≫ b K I = a ≫ c
    rw [← Category.assoc, pullback.lift_fst, hX]
    exact (polynomialProjectivePoint_comp_structureMap K w hw).symm
  let f (p : I × J) := segreProjectiveChartMap K p.1 p.2
  have hF (p : I × J) : f p ≫ c = O.f p ≫ z :=
    (segreProjectiveChartMap_comp_structureMap K p.1 p.2).trans (segreProductChart_over K p.1 p.2).symm
  have hA (p : I × J) : genericChart K p.1 p.2 ≫ f p = a :=
    segreProjectiveChartMap_evaluation K p.1 p.2 ℓ r (leftCoordinates_ne_zero K p.1)
      (rightCoordinates_ne_zero K p.2) i₀ j₀ (leftCoordinates_ne_zero K i₀) (rightCoordinates_ne_zero K j₀)
  obtain ⟨g, ⟨hg, hG⟩, _⟩ := glueOver_of_dominant z c O d a hBase
    (fun p => genericChart K p.1 p.2) hd f hF hA
  exact ⟨g, hg, fun i j => hG (i, j)⟩

end

end Uniruledness.AbelianCover
