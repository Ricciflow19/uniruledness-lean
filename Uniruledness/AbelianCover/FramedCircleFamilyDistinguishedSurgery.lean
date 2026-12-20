import Uniruledness.AbelianCover.FramedCircleFamilyCoverComposition
import Uniruledness.AbelianCover.FramedCircleTubeTransferThroughFamily

/-! Surgery on all retained circles followed by the distinguished
circle gives the original finite surgery family, and conversely. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (n : ℕ) := 𝓘(ℝ, Euc (n + 2))

variable {M W Y ι : Type} [Finite ι] [TopologicalSpace M] [TopologicalSpace W] [TopologicalSpace Y]
  {n : ℕ} [ChartedSpace (Euc (n + 2)) M] [IsManifold (J n) ∞ M]
  [ChartedSpace (Euc (n + 2)) W] [ChartedSpace (Euc (n + 2)) Y]

set_option maxHeartbeats 18000000 in
set_option synthInstance.maxHeartbeats 500000 in
/-- With all retained surgery caps already attached and the remaining
distinguished frame transferred exactly, an original marked family
surgery cover exists precisely when the last marked circle surgery
cover exists on the retained surgery manifold. -/
theorem framedCircleFamilySurgeryCover_iff_distinguished_surgery
    (A : ι → FramedInteriorCircleTube (J n) M (n + 1)) (i : ι)
    [Nonempty {j : ι // j ≠ i}]
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hRad : b < (A i).radius)
    (ρ : ι → M → ℝ) (hρ : ∀ j, Continuous (ρ j))
    [Nonempty (circleFamilySurgeryExterior a hρ)] [Nonempty (circleSurgeryCap n b)]
    (R : FramedCircleFamilySurgeryCover (fun j : {j : ι // j ≠ i} => A j.val) a b
      (circleFamilySurgeryExterior a (fun j : {j : ι // j ≠ i} => hρ j.val)) W)
    (B : FramedInteriorCircleTube (J n) W (n + 1)) (σ : W → ℝ) (hσ : Continuous σ)
    (hLeft : ∀ x, σ (R.exterior x) = ρ i x.val)
    (hRight : ∀ j y, σ (R.cap j y) = b)
    (hRadius : ∀ p v, ‖v‖ ≤ b → σ (B.tube (p, v)) = ‖v‖)
    (hCoords : ∀ z ∈ (A i).tube.source, ∃ x :
      circleFamilySurgeryExterior a (fun j : {j : ι // j ≠ i} => hρ j.val),
      x.val = (A i).tube z ∧ B.tube z = R.exterior x) :
    Nonempty (FramedCircleFamilySurgeryCover A a b (circleFamilySurgeryExterior a hρ) Y) ↔
      Nonempty (FramedCircleFamilySurgeryCover (fun _ : Unit => B) a b
        (circleFamilySurgeryExterior a (fun _ : Unit => hσ)) Y) := by
  classical
  let U := circleFamilySurgeryExterior a hρ
  let V := circleFamilySurgeryExterior a (fun j : {j : ι // j ≠ i} => hρ j.val)
  let P := circleFamilySurgeryExterior a (fun _ : Unit => hσ)
  let K := circleSurgeryCap n b
  let := circleSurgeryCapEuclideanChartedSpace n b
  let := circleSurgeryCap_isManifold n b
  let I := {j : ι // j ≠ i}
  let Q := Σ _ : I, K
  let : ChartedSpace (Euc (n + 2)) Q := sigmaManifoldChartedSpace
  let : IsManifold (J n) ∞ Q := sigmaManifold_isManifold
  let : Nonempty Q := ⟨⟨Classical.choice inferInstance, Classical.choice inferInstance⟩⟩
  let d (x : U) : V := ⟨x.val, fun j => x.property j.val⟩
  have hd (x : U) : R.exterior (d x) ∈ P := by
    intro _
    change a < σ (R.exterior (d x))
    rw [hLeft]
    exact x.property i
  have hK (q : Q) : R.cap q.1 q.2 ∈ P := by
    intro _
    change a < σ (R.cap q.1 q.2)
    rw [hRight]
    exact hab
  let f (x : U) : P := ⟨R.exterior (d x), hd x⟩
  let g (q : Q) : P := ⟨R.cap q.1 q.2, hK q⟩
  have hFD : IsLocalDiffeomorph (J n) (J n) ∞ f := by
    have hD : IsLocalDiffeomorph (J n) (J n) ∞ d :=
      isLocalDiffeomorph_to_opens (isLocalDiffeomorph_opensInclusion (I := J n) U) V
        (fun x => (d x).property)
    exact isLocalDiffeomorph_to_opens (fun x => (hD x).comp _ _ (R.exterior_local (d x))) P hd
  have hGD : IsLocalDiffeomorph (J n) (J n) ∞ g :=
    isLocalDiffeomorph_to_opens R.capMap_local P hK
  have hFInj : Injective f := fun _ _ h =>
    Subtype.ext (congrArg (Subtype.val : V → M) (R.exterior_injective (congrArg Subtype.val h)))
  have hGInj : Injective g := fun _ _ h => R.capMap_injective (congrArg Subtype.val h)
  have hCoverP (z : P) : z ∈ range f ∪ range g := by
    rcases R.cover z.val with ⟨x, hx⟩ | hz
    · have hxU : x.val ∈ U := by
        intro j
        by_cases hj : j = i
        · subst j
          have hh := z.property ()
          change a < σ z.val at hh
          rw [← hx, hLeft] at hh
          exact hh
        · exact x.property ⟨j, hj⟩
      exact Or.inl ⟨⟨x.val, hxU⟩, Subtype.ext hx⟩
    · obtain ⟨j, y, hy⟩ := mem_iUnion.mp hz
      exact Or.inr ⟨⟨j, y⟩, Subtype.ext hy⟩
  have hTranslated (x : U) (y : K) :
      FramedCircleAnnulusRel B a b (f x).val y.val ↔ FramedCircleAnnulusRel (A i) a b x.val y.val :=
    framedCircleAnnulusRel_transfer (A i) B V R.exterior R.exterior_injective hCoords ha hRad (d x) y.val
  have hMiss (q : Q) (y : K) : ¬ FramedCircleAnnulusRel B a b (g q).val y.val := by
    rintro ⟨r, p, v, hr, he, _⟩
    have hNorm : ‖r • v.val‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ha.trans hr.1), mem_sphere_zero_iff_norm.mp v.property, mul_one]
    have h := congrArg σ he
    change σ (R.cap q.1 q.2) = σ (B.tube (p, r • v.val)) at h
    rw [hRight, hRadius p _ (hNorm.trans_le hr.2.le), hNorm] at h
    exact hr.2.ne h.symm
  constructor
  · rintro ⟨S⟩
    let Z : Opens Y := ⟨range S.exterior ∪ ⋃ j : I, range (S.cap j.val),
      S.exterior_local.image.isOpen.union (isOpen_iUnion (fun j => (S.cap_local j.val).image.isOpen))⟩
    let f' (x : U) : Z := ⟨S.exterior x, Or.inl (mem_range_self _)⟩
    let g' (q : Q) : Z := ⟨S.cap q.1.val q.2, Or.inr (mem_iUnion.mpr ⟨q.1, mem_range_self _⟩)⟩
    have hFD' : IsLocalDiffeomorph (J n) (J n) ∞ f' :=
      isLocalDiffeomorph_to_opens S.exterior_local Z (fun x => (f' x).property)
    have hGD' : IsLocalDiffeomorph (J n) (J n) ∞ g' :=
      isLocalDiffeomorph_to_opens
        (sigmaManifold_isLocalDiffeomorph_of_pieces _ fun j : I => S.cap_local j.val) Z
        (fun q => (g' q).property)
    have hFI' : Injective f' := fun _ _ h => S.exterior_injective (congrArg Subtype.val h)
    have hGI' : Injective g' := by
      rintro ⟨j, y⟩ ⟨l, z⟩ h
      have he := congrArg Subtype.val h
      by_cases e : j = l
      · subst l
        exact congrArg (Sigma.mk j) (S.cap_injective j.val he)
      · exact (disjoint_left.mp (S.disjoint_caps (show j.val ≠ l.val from fun e' => e (Subtype.ext e')))
          (mem_range_self y) ⟨z, he.symm⟩).elim
    have hCoverZ (z : Z) : z ∈ range f' ∪ range g' := by
      rcases z.property with ⟨x, hx⟩ | hz
      · exact Or.inl ⟨x, Subtype.ext hx⟩
      · obtain ⟨j, y, he⟩ := mem_iUnion.mp hz
        exact Or.inr ⟨⟨j, y⟩, Subtype.ext he⟩
    have hRel (x : U) (q : Q) : f x = g q ↔ f' x = g' q := by
      have h₁ : f x = g q ↔ R.exterior (d x) = R.cap q.1 q.2 :=
        ⟨congrArg (Subtype.val : P → W), fun h => Subtype.ext (show (f x).val = (g q).val from h)⟩
      have h₂ : f' x = g' q ↔ S.exterior x = S.cap q.1.val q.2 :=
        ⟨congrArg (Subtype.val : Z → Y), fun h => Subtype.ext (show (f' x).val = (g' q).val from h)⟩
      exact h₁.trans ((R.overlap q.1 (d x) q.2).trans ((S.overlap q.1.val x q.2).symm.trans h₂.symm))
    obtain ⟨D, hF, hG⟩ := exists_diffeomorph_of_matching_local_diffeomorph_covers
      f g f' g' hFInj hGInj hFI' hGI' hFD hGD hFD' hGD' hCoverP hCoverZ hRel
    let j : P → Y := Subtype.val ∘ D
    have hj : IsLocalDiffeomorph (J n) (J n) ∞ j := isLocalDiffeomorph_inclusion_comp_diffeomorph Z D
    have hF' (x : U) : j (f x) = S.exterior x := congrArg Subtype.val (hF x)
    have hG' (q : Q) : j (g q) = S.cap q.1.val q.2 := congrArg Subtype.val (hG q)
    refine ⟨{
        exterior := j
        cap := fun _ => S.cap i
        exterior_injective := Subtype.val_injective.comp D.injective
        cap_injective := fun _ => S.cap_injective i
        exterior_local := hj
        cap_local := fun _ => S.cap_local i
        overlap := ?_
        disjoint_caps := fun k l h => (h (Subsingleton.elim k l)).elim
        cover := ?_ }⟩
    · intro _ x y
      rcases hCoverP x with ⟨x', rfl⟩ | ⟨q, rfl⟩
      · rw [hF']
        exact (S.overlap i x' y).trans (hTranslated x' y).symm
      · rw [hG']
        exact iff_of_false (fun he => disjoint_left.mp (S.disjoint_caps q.1.property)
          (mem_range_self q.2) ⟨y, he.symm⟩) (hMiss q y)
    · intro z
      rcases S.cover z with ⟨x, rfl⟩ | hz
      · exact Or.inl ⟨f x, hF' x⟩
      · obtain ⟨k, y, rfl⟩ := mem_iUnion.mp hz
        by_cases hk : k = i
        · subst k
          exact Or.inr (mem_iUnion.mpr ⟨(), mem_range_self y⟩)
        · exact Or.inl ⟨g ⟨⟨k, hk⟩, y⟩, hG' _⟩
  · rintro ⟨T⟩
    let cap (k : ι) (y : K) := if h : k = i then T.cap () y else T.exterior (g ⟨⟨k, h⟩, y⟩)
    have hCapI (y : K) : cap i y = T.cap () y := dite_eq_left rfl
    have hCapRest (k : I) (y : K) : cap k.val y = T.exterior (g ⟨k, y⟩) := dite_eq_right k.property
    have hRestInj (k : I) : Injective (fun y : K => g ⟨k, y⟩) :=
      fun _ _ h => congrArg (fun q : Q => q.2) (hGInj h)
    have hRestLocal (k : I) : IsLocalDiffeomorph (J n) (J n) ∞ (fun y : K => g ⟨k, y⟩) :=
      fun y => (sigmaManifold_isLocalDiffeomorph_mk (E := Euc (n + 2)) (X := fun _ : I => K) k y).comp _ _ (hGD _)
    have hCapInj (k : ι) : Injective (cap k) := by
      by_cases h : k = i
      · subst k
        rw [show cap i = T.cap () from funext hCapI]
        exact T.cap_injective ()
      · rw [show cap k = fun y => T.exterior (g ⟨⟨k, h⟩, y⟩) from funext (hCapRest ⟨k, h⟩)]
        exact T.exterior_injective.comp (hRestInj ⟨k, h⟩)
    have hCapLocal (k : ι) : IsLocalDiffeomorph (J n) (J n) ∞ (cap k) := by
      by_cases h : k = i
      · subst k
        rw [show cap i = T.cap () from funext hCapI]
        exact T.cap_local ()
      · rw [show cap k = fun y => T.exterior (g ⟨⟨k, h⟩, y⟩) from funext (hCapRest ⟨k, h⟩)]
        exact fun y => (hRestLocal ⟨k, h⟩ y).comp _ _ (T.exterior_local _)
    refine ⟨{
        exterior := T.exterior ∘ f
        cap := cap
        exterior_injective := T.exterior_injective.comp hFInj
        cap_injective := hCapInj
        exterior_local := fun x => (hFD x).comp _ _ (T.exterior_local _)
        cap_local := hCapLocal
        overlap := ?_
        disjoint_caps := ?_
        cover := ?_ }⟩
    · intro k x y
      by_cases h : k = i
      · subst k
        rw [hCapI]
        exact (T.overlap () (f x) y).trans (hTranslated x y)
      · let k' : I := ⟨k, h⟩
        rw [hCapRest k']
        change T.exterior (f x) = T.exterior (g ⟨k', y⟩) ↔ _
        rw [T.exterior_injective.eq_iff]
        exact (show f x = g ⟨k', y⟩ ↔ R.exterior (d x) = R.cap k' y from
          ⟨congrArg Subtype.val, fun he => Subtype.ext (show (f x).val = (g ⟨k', y⟩).val from he)⟩).trans (R.overlap k' (d x) y)
    · intro k l hkl
      apply disjoint_left.mpr
      rintro z ⟨x, rfl⟩ ⟨y, he⟩
      by_cases hk : k = i
      · subst k
        rw [hCapI, hCapRest ⟨l, Ne.symm hkl⟩] at he
        exact hMiss ⟨⟨l, Ne.symm hkl⟩, y⟩ x ((T.overlap () _ _).mp he)
      · by_cases hl : l = i
        · subst l
          rw [hCapI, hCapRest ⟨k, hk⟩] at he
          exact hMiss ⟨⟨k, hk⟩, x⟩ y ((T.overlap () _ _).mp he.symm)
        · rw [hCapRest ⟨k, hk⟩, hCapRest ⟨l, hl⟩] at he
          have hh := hGInj (T.exterior_injective he)
          exact hkl (congrArg (fun q : Q => q.1.val) hh).symm
    · intro z
      rcases T.cover z with ⟨x, rfl⟩ | hz
      · rcases hCoverP x with ⟨x', rfl⟩ | ⟨q, rfl⟩
        · exact Or.inl (mem_range_self x')
        · exact Or.inr (mem_iUnion.mpr ⟨q.1.val, q.2, hCapRest q.1 q.2⟩)
      · obtain ⟨k, y, rfl⟩ := mem_iUnion.mp hz
        cases k
        exact Or.inr (mem_iUnion.mpr ⟨i, y, hCapI y⟩)

end

end Uniruledness.AbelianCover
