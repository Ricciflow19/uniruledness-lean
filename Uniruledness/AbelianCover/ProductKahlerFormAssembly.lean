import Uniruledness.AbelianCover.ProductProjectionFormAssembly
import Uniruledness.AbelianCover.ProjectiveMetricLocalPositivity

/-!
# Positivity of the assembled Kähler form on a product atlas
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap Set
open scoped ContDiff

noncomputable section

variable {M N I J K L : Type*} [TopologicalSpace M] [TopologicalSpace N] [Fintype I] [Fintype J]
private abbrev V := I → ℂ
private abbrev W := J → ℂ
private abbrev E := V (I := I) × W (J := J)
private abbrev A {X Y B : Type*} [TopologicalSpace X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (e : B → OpenPartialHomeomorph X Y) := fun i j x => fderiv ℂ ((e i).symm.trans (e j)) x

variable {c : K → OpenPartialHomeomorph M (V (I := I))} {d : L → OpenPartialHomeomorph N (W (J := J))}
  {s : M → K} {t : N → L}
  (hc : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source → AnalyticAt ℂ ((c i).symm.trans (c j)) x)
  (hd : ∀ i j x, x ∈ ((d i).symm.trans (d j)).source → AnalyticAt ℂ ((d i).symm.trans (d j)) x)
  (hs : ∀ x, x ∈ (c (s x)).source) (ht : ∀ y, y ∈ (d (t y)).source)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The assembled sum of two positive closed (1,1) forms is a positive
closed (1,1) form on the product charts. -/
theorem productClosedChartTwoFormAssembly_kahler
    (η : closedChartTwoForms c (A c)) (ξ : closedChartTwoForms d (A d))
    (hη : η ∈ realOneOneChartForms c (A c)) (hξ : ξ ∈ realOneOneChartForms d (A d))
    (hpη : ∀ i x, x ∈ (c i).target → PositiveOnComplexLines (η.val i x))
    (hpξ : ∀ j y, y ∈ (d j).target → PositiveOnComplexLines (ξ.val j y)) :
    let P := holomorphicProductCharts c d
    let form := productClosedChartTwoFormAssembly hc hd hs ht η ξ
    form ∈ realOneOneChartForms P (A P) ∧
      ∀ i x, x ∈ (P i).target → PositiveOnComplexLines (form.val i x) := by
  let P := holomorphicProductCharts c d
  let form := productClosedChartTwoFormAssembly hc hd hs ht η ξ
  have hVal (i : K × L) (x : E (I := I) (J := J)) (hx : x ∈ (P i).target) : form.val i x =
      (η.val i.1 x.1).compContinuousLinearMap (ContinuousLinearMap.fst ℝ (V (I := I)) (W (J := J))) +
      (ξ.val i.2 x.2).compContinuousLinearMap (ContinuousLinearMap.snd ℝ (V (I := I)) (W (J := J))) :=
    productClosedChartTwoFormAssembly_val hc hd hs ht η ξ i.1 i.2 x hx
  refine ⟨?_ ,?_⟩
  · intro i x hx u v
    rw [hVal i x hx]
    have hFst (u v : E (I := I) (J := J)) : (fun j : Fin 2 => (![u,v] j).1) = ![u.1,v.1] := by
      funext j
      fin_cases j <;> rfl
    have hSnd (u v : E (I := I) (J := J)) : (fun j : Fin 2 => (![u,v] j).2) = ![u.2,v.2] := by
      funext j
      fin_cases j <;> rfl
    change η.val i.1 x.1 (fun j : Fin 2 => (![Complex.I • u,Complex.I • v] j).1) +
        ξ.val i.2 x.2 (fun j : Fin 2 => (![Complex.I • u,Complex.I • v] j).2) =
      η.val i.1 x.1 (fun j : Fin 2 => (![u,v] j).1) +
        ξ.val i.2 x.2 (fun j : Fin 2 => (![u,v] j).2)
    rw [hFst,hSnd,hFst,hSnd]
    exact congrArg₂ (· + ·) (hη i.1 x.1 hx.1 u.1 v.1) (hξ i.2 x.2 hx.2 u.2 v.2)
  · intro i x hx
    rw [hVal i x hx]
    exact positiveOnComplexLines_add_joint_pullback _ _ (hpη i.1 x.1 hx.1) (hpξ i.2 x.2 hx.2)
      (ContinuousLinearMap.fst ℂ (V (I := I)) (W (J := J)))
      (ContinuousLinearMap.snd ℂ (V (I := I)) (W (J := J))) (fun _ _ h => h)

end

end Uniruledness.AbelianCover
