import Uniruledness.AbelianCover.CircleSurgeryDualSphere

/-! A fixed normal direction in a surgery cap gives the smooth
immersed complex disk transverse to its belt sphere. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev H (n : ℕ) := J (Euc (n + 2))
private abbrev Sphere (n : ℕ) := sphere (0 : Euc (n + 1)) 1

/-- The open complex coordinate disk of radius `b`. -/
def circleSurgeryComplexDisk (b : ℝ) : Opens ℂ := ⟨ball 0 b, isOpen_ball⟩

variable {M Y ι : Type} [Finite ι] [TopologicalSpace M] [TopologicalSpace Y]
  {n : ℕ} [ChartedSpace (Euc (n + 2)) M] [ChartedSpace (Euc (n + 2)) Y]
  {A : ι → FramedInteriorCircleTube (H n) M (n + 1)}
  {a b : ℝ} {ρ : ι → M → ℝ} {hρ : ∀ i, Continuous (ρ i)}

namespace FramedCircleFamilySurgeryCover

/-- The cap plane at the given point of the belt sphere. -/
def capNormalDisk (S : FramedCircleFamilySurgeryCover A a b (circleFamilySurgeryExterior a hρ) Y)
    (i : ι) (q : Sphere n) (z : circleSurgeryComplexDisk b) : Y :=
  S.cap i ⟨(z.val, q), mem_ball_zero_iff.mp z.property⟩

/-- Different complex coordinates give distinct points of the disk. -/
theorem capNormalDisk_injective
    (S : FramedCircleFamilySurgeryCover A a b (circleFamilySurgeryExterior a hρ) Y)
    (i : ι) (q : Sphere n) : Injective (S.capNormalDisk i q) := by
  intro z w h
  exact Subtype.ext (congrArg (fun p : circleSurgeryCap n b => p.val.1) (S.cap_injective i h))

local instance capDiskComplexDimension : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
local instance capDiskSphereDimension (n : ℕ) : Fact (finrank ℝ (Euc (n + 1)) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

set_option maxHeartbeats 6000000 in
/-- The cap plane is smooth and its differential is injective. Its
first coordinate is an exact smooth left inverse before applying
the cap's local diffeomorphism. -/
theorem capNormalDisk_smooth_immersion [IsManifold (H n) ∞ Y]
    (S : FramedCircleFamilySurgeryCover A a b (circleFamilySurgeryExterior a hρ) Y)
    (i : ι) (q : Sphere n) :
    ContMDiff (J ℂ) (H n) ∞ (S.capNormalDisk i q) ∧
      ∀ z, Injective (mfderiv (J ℂ) (H n) (S.capNormalDisk i q) z) := by
  let X := circleSurgeryComplexDisk b
  let K := circleSurgeryCap n b
  let : ChartedSpace (ℂ × Euc n) K := inferInstanceAs (ChartedSpace (ModelProd ℂ (Euc n)) K)
  have hN : IsManifold ((J ℂ).prod (𝓡 n)) ∞ K := by infer_instance
  let : IsManifold (J (ℂ × Euc n)) ∞ K := by
    rw [show J (ℂ × Euc n) = (J ℂ).prod (𝓡 n) from modelWithCornersSelf_prod]
    exact hN
  let : ChartedSpace (ℂ × Euc n) (ℂ × Sphere n) := inferInstanceAs (ChartedSpace (ModelProd ℂ (Euc n)) (ℂ × Sphere n))
  let := circleSurgeryCapEuclideanChartedSpace n b
  let := circleSurgeryCap_isManifold n b
  let k (z : X) : K := ⟨(z.val, q), mem_ball_zero_iff.mp z.property⟩
  let p (z : K) : X := ⟨z.val.1, mem_ball_zero_iff.mpr z.property⟩
  have hkN : ContMDiff (J ℂ) (J (ℂ × Euc n)) ∞ k := by
    rw [show J (ℂ × Euc n) = (J ℂ).prod (𝓡 n) from modelWithCornersSelf_prod]
    exact (ContMDiff.subtypeVal_comp_iff K k).mp
      (contMDiff_subtype_val.prodMk contMDiff_const)
  have hpN : ContMDiff (J (ℂ × Euc n)) (J ℂ) ∞ p := by
    rw [show J (ℂ × Euc n) = (J ℂ).prod (𝓡 n) from modelWithCornersSelf_prod]
    exact (ContMDiff.subtypeVal_comp_iff X p).mp
      (contMDiff_fst.comp contMDiff_subtype_val)
  have hTo : ContMDiff (J (ℂ × Euc n)) (H n) ∞ (id : K → K) :=
    contMDiff_id_to_realLinearChartedSpace (circleSurgeryCapModelCoordinates n)
  have hFrom : ContMDiff (H n) (J (ℂ × Euc n)) ∞ (id : K → K) :=
    contMDiff_id_from_realLinearChartedSpace (circleSurgeryCapModelCoordinates n)
  have hk : ContMDiff (J ℂ) (H n) ∞ k := hTo.comp hkN
  have hp : ContMDiff (H n) (J ℂ) ∞ p := hpN.comp hFrom
  have hS := (S.cap_local i).contMDiff
  refine ⟨hS.comp hk, fun z => ?_⟩
  have hpK : p ∘ k = (id : X → X) := funext fun z => Subtype.ext rfl
  have hDer : mfderiv (H n) (J ℂ) p (k z) ∘SL mfderiv (J ℂ) (H n) k z =
      ContinuousLinearMap.id ℝ ℂ := by
    rw [← mfderiv_comp z ((hp (k z)).mdifferentiableAt (by simp))
      ((hk z).mdifferentiableAt (by simp)), hpK, mfderiv_id]
    rfl
  have hkInj : Injective (mfderiv (J ℂ) (H n) k z) := by
    intro x y he
    have he' := congrArg (mfderiv (H n) (J ℂ) p (k z)) he
    change (mfderiv (H n) (J ℂ) p (k z) ∘SL mfderiv (J ℂ) (H n) k z) x =
      (mfderiv (H n) (J ℂ) p (k z) ∘SL mfderiv (J ℂ) (H n) k z) y at he'
    rw [hDer] at he'
    exact he'
  obtain ⟨L, hL⟩ := (S.cap_local i (k z)).isInvertible_mfderiv (by simp)
  change Injective (mfderiv (J ℂ) (H n) (S.cap i ∘ k) z)
  rw [mfderiv_comp z ((hS (k z)).mdifferentiableAt (by simp))
    ((hk z).mdifferentiableAt (by simp)), ← hL]
  exact L.injective.comp hkInj

end FramedCircleFamilySurgeryCover

end

end Uniruledness.AbelianCover
