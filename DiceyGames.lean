import Mathlib

/-!
Matching pennies with pairwise shared dice (Brice, Henzinger, Thejaswini, arXiv:2601.18303).
Each pair of players shares one uniform die, seen by these two players only. The team wants both
P(all say Heads) and P(all say Tails) large. We prove: the value is at most 2^(-n/2), with equality
for even n, and the conjectured value for odd n is exceeded for every odd n ≥ 5.
-/

open MeasureTheory Set
open scoped ENNReal unitInterval

namespace DiceyGames

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One die for every unordered pair of distinct players. -/
abbrev Die (ι : Type*) := {e : Sym2 ι // ¬ e.IsDiag}

/-- All dice are independent and uniform on [0,1]. -/
abbrev Rolls (ι : Type*) := Die ι → I

/-- Player `i` says Heads with probability `f i`, which depends only on the dice `i` sees. -/
structure Strategy (ι : Type*) where
  f : ι → Rolls ι → ℝ
  meas : ∀ i, Measurable (f i)
  nonneg : ∀ i x, 0 ≤ f i x
  le_one : ∀ i x, f i x ≤ 1
  sees : ∀ i, DependsOn (f i) {e : Die ι | i ∈ e.1}

noncomputable def heads (S : Strategy ι) : ℝ := ∫ x, ∏ i, S.f i x
noncomputable def tails (S : Strategy ι) : ℝ := ∫ x, ∏ i, (1 - S.f i x)

/-- The value of the game. -/
noncomputable def value (ι : Type*) [Fintype ι] [DecidableEq ι] : ℝ :=
  ⨆ S : Strategy ι, min (heads S) (tails S)

/-! ### Finner's inequality for pairwise dice -/

section Finner

lemma dependsOn_lmarginal {δ : Type*} [DecidableEq δ] {g : (δ → I) → ℝ≥0∞} {A : Set δ}
    (hg : DependsOn g A) (s : Finset δ) :
    DependsOn (∫⋯∫⁻_s, g ∂(fun _ => (volume : Measure I))) A := by
  intro x y h
  unfold lmarginal
  refine lintegral_congr fun t => hg fun i hi => ?_
  simp only [Function.updateFinset]
  split_ifs
  · rfl
  · exact h i hi

lemma finner_aux (g : ι → Rolls ι → ℝ≥0∞) (hm : ∀ i, Measurable (g i))
    (hd : ∀ i, DependsOn (g i) {e : Die ι | i ∈ e.1}) (s : Finset (Die ι)) (x : Rolls ι) :
    (∫⋯∫⁻_s, (fun x => ∏ i, g i x) ∂(fun _ => (volume : Measure I))) x ≤
      ∏ i, ((∫⋯∫⁻_s, (fun x => g i x ^ (2:ℝ)) ∂(fun _ => (volume : Measure I))) x) ^ (1/2:ℝ) := by
  have hm2 : ∀ i, Measurable fun x => g i x ^ (2:ℝ) := fun i => (hm i).pow_const _
  have hd2 : ∀ i, DependsOn (fun x => g i x ^ (2:ℝ)) {e : Die ι | i ∈ e.1} :=
    fun i a b h => by simp only [hd i h]
  induction s using Finset.induction_on generalizing x with
  | empty =>
    simp only [lmarginal_empty]
    refine le_of_eq (Finset.prod_congr rfl fun i _ => ?_)
    rw [← ENNReal.rpow_mul]; norm_num
  | insert e s he ih =>
    set G : ι → Rolls ι → ℝ≥0∞ :=
      fun i => ∫⋯∫⁻_s, (fun x => g i x ^ (2:ℝ)) ∂(fun _ => (volume : Measure I)) with hG
    have hGm : ∀ i, Measurable (G i) := fun i => (hm2 i).lmarginal _
    have hGd : ∀ i, DependsOn (G i) {e : Die ι | i ∈ e.1} := fun i => dependsOn_lmarginal (hd2 i) s
    have hconst : ∀ i, i ∉ e.1 → ∀ t, G i (Function.update x e t) = G i x := by
      intro i hi t
      refine hGd i fun a ha => Function.update_of_ne ?_ _ _
      rintro rfl; exact hi ha
    rw [lmarginal_insert _ (Finset.measurable_prod _ fun i _ => hm i) he]
    have hR : ∀ i, (∫⋯∫⁻_insert e s, (fun x => g i x ^ (2:ℝ)) ∂(fun _ => (volume : Measure I))) x
        = ∫⁻ t, G i (Function.update x e t) := fun i => lmarginal_insert _ (hm2 i) he x
    simp_rw [hR]
    obtain ⟨⟨j, k⟩, hjk⟩ := e
    have hne : j ≠ k := by simpa using hjk
    have hkj : k ∈ Finset.univ.erase j := by simp [hne.symm]
    refine (lintegral_mono fun t => ih _).trans ?_
    have split : ∀ F : ι → ℝ≥0∞, ∏ i, F i = F j * (F k * ∏ i ∈ (Finset.univ.erase j).erase k, F i) := by
      intro F
      rw [Finset.mul_prod_erase _ _ hkj, Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    have hnot : ∀ i ∈ (Finset.univ.erase j).erase k, i ∉ (s(j, k) : Sym2 ι) := by
      intro i hi; simp at hi ⊢; tauto
    have um : Measurable fun t : I => Function.update x ⟨s(j,k), hjk⟩ t := measurable_update x
    rw [split fun i => (∫⁻ t, G i (Function.update x ⟨s(j,k), hjk⟩ t)) ^ (1/2:ℝ)]
    calc ∫⁻ t, ∏ i, G i (Function.update x ⟨s(j,k), hjk⟩ t) ^ (1/2:ℝ)
        = ∫⁻ t, (G j (Function.update x ⟨s(j,k), hjk⟩ t) ^ (1/2:ℝ) *
            G k (Function.update x ⟨s(j,k), hjk⟩ t) ^ (1/2:ℝ)) *
            ∏ i ∈ (Finset.univ.erase j).erase k, G i x ^ (1/2:ℝ) := by
          refine lintegral_congr fun t => ?_
          rw [split, ← mul_assoc]
          congr 1
          exact Finset.prod_congr rfl fun i hi => by rw [hconst i (hnot i hi)]
      _ = (∫⁻ t, G j (Function.update x ⟨s(j,k), hjk⟩ t) ^ (1/2:ℝ) *
            G k (Function.update x ⟨s(j,k), hjk⟩ t) ^ (1/2:ℝ)) *
            ∏ i ∈ (Finset.univ.erase j).erase k, G i x ^ (1/2:ℝ) :=
          lintegral_mul_const _ ((((hGm j).comp um).pow_const _).mul (((hGm k).comp um).pow_const _))
      _ ≤ _ := by
          rw [← mul_assoc]
          refine mul_le_mul' ?_ (le_of_eq (Finset.prod_congr rfl fun i hi => ?_))
          · have H := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure I)
              Real.HolderConjugate.two_two
              (((hGm j).comp um).pow_const (1/2:ℝ)).aemeasurable
              (((hGm k).comp um).pow_const (1/2:ℝ)).aemeasurable
            have e2 : ∀ y : ℝ≥0∞, (y ^ (1/2:ℝ)) ^ (2:ℝ) = y := fun y => by
              rw [← ENNReal.rpow_mul]; norm_num
            simp only [Pi.mul_apply, Function.comp_apply, e2] at H
            exact H
          · simp_rw [hconst i (hnot i hi)]; simp

/-- Finner's inequality when every die is seen by exactly two players. -/
theorem finner (g : ι → Rolls ι → ℝ≥0∞) (hm : ∀ i, Measurable (g i))
    (hd : ∀ i, DependsOn (g i) {e : Die ι | i ∈ e.1}) :
    ∫⁻ x, ∏ i, g i x ≤ ∏ i, (∫⁻ x, g i x ^ (2:ℝ)) ^ (1/2:ℝ) := by
  have h := finner_aux g hm hd Finset.univ (fun _ => 0)
  simpa only [← lintegral_eq_lmarginal_univ, ← volume_pi] using h

theorem finner_real (f : ι → Rolls ι → ℝ) (hm : ∀ i, Measurable (f i))
    (h0 : ∀ i x, 0 ≤ f i x) (h1 : ∀ i x, f i x ≤ 1)
    (hd : ∀ i, DependsOn (f i) {e : Die ι | i ∈ e.1}) :
    ∫ x, ∏ i, f i x ≤ ∏ i, √(∫ x, f i x) := by
  have hint : ∀ i, Integrable (f i) := fun i =>
    Integrable.of_bound (hm i).aestronglyMeasurable 1
      (.of_forall fun x => by rw [Real.norm_of_nonneg (h0 i x)]; exact h1 i x)
  have H := finner (fun i x => ENNReal.ofReal (f i x)) (fun i => (hm i).ennreal_ofReal)
    (fun i a b h => by simp only [hd i h])
  have hp : ∀ x, 0 ≤ ∏ i, f i x := fun x => Finset.prod_nonneg fun i _ => h0 i x
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hp)
    (Finset.measurable_prod _ fun i _ => hm i).aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _) ?_
  simp_rw [ENNReal.ofReal_prod_of_nonneg fun i _ => h0 i _]
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ => Real.sqrt_nonneg _]
  refine H.trans (Finset.prod_le_prod' fun i _ => ?_)
  rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg (h0 i)) (by norm_num),
    ofReal_integral_eq_lintegral_ofReal (hint i) (.of_forall (h0 i))]
  refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_) (by norm_num)
  have : ENNReal.ofReal (f i x) ≤ 1 := by simpa using h1 i x
  calc ENNReal.ofReal (f i x) ^ (2:ℝ) ≤ ENNReal.ofReal (f i x) ^ (1:ℝ) :=
        ENNReal.rpow_le_rpow_of_exponent_ge this (by norm_num)
    _ = _ := ENNReal.rpow_one _

end Finner

/-! ### Upper bound -/

theorem heads_mul_tails_le (S : Strategy ι) :
    heads S * tails S ≤ (1/2:ℝ) ^ Fintype.card ι := by
  have hint : ∀ i, Integrable (S.f i) := fun i =>
    Integrable.of_bound (S.meas i).aestronglyMeasurable 1
      (.of_forall fun x => by rw [Real.norm_of_nonneg (S.nonneg i x)]; exact S.le_one i x)
  have hH := finner_real S.f S.meas S.nonneg S.le_one S.sees
  have hT := finner_real (fun i x => 1 - S.f i x) (fun i => measurable_const.sub (S.meas i))
    (fun i x => sub_nonneg.2 (S.le_one i x)) (fun i x => by linarith [S.nonneg i x])
    (fun i a b h => by simp only [S.sees i h])
  have hT0 : 0 ≤ tails S := integral_nonneg fun x => Finset.prod_nonneg fun i _ =>
    sub_nonneg.2 (S.le_one i x)
  calc heads S * tails S
      ≤ (∏ i, √(∫ x, S.f i x)) * ∏ i, √(∫ x, (1 - S.f i x)) :=
        mul_le_mul hH hT hT0 (Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _)
    _ = ∏ i, (√(∫ x, S.f i x) * √(∫ x, (1 - S.f i x))) := Finset.prod_mul_distrib.symm
    _ ≤ ∏ _i : ι, (1/2:ℝ) := by
        refine Finset.prod_le_prod (fun i _ => by positivity) fun i _ => ?_
        have hp : 0 ≤ ∫ x, S.f i x := integral_nonneg (S.nonneg i)
        rw [integral_sub (integrable_const _) (hint i), ← Real.sqrt_mul hp]
        simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
        refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
        nlinarith [sq_nonneg ((∫ x, S.f i x) - 1/2)]
    _ = _ := by simp

theorem min_le_sqrt (S : Strategy ι) :
    min (heads S) (tails S) ≤ √((1/2:ℝ) ^ Fintype.card ι) := by
  have hH0 : 0 ≤ heads S := integral_nonneg fun x => Finset.prod_nonneg fun i _ => S.nonneg i x
  have hT0 : 0 ≤ tails S := integral_nonneg fun x => Finset.prod_nonneg fun i _ =>
    sub_nonneg.2 (S.le_one i x)
  refine Real.le_sqrt_of_sq_le (le_trans ?_ (heads_mul_tails_le S))
  rw [sq]
  exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min hH0 hT0) hH0

lemma le_value (S : Strategy ι) : min (heads S) (tails S) ≤ value ι :=
  le_ciSup (f := fun S : Strategy ι => min (heads S) (tails S))
    ⟨_, by rintro _ ⟨S, rfl⟩; exact min_le_sqrt S⟩ S

/-- For every number `n` of players the value is at most 2^(-n/2). -/
theorem value_le : value ι ≤ √((1/2:ℝ) ^ Fintype.card ι) :=
  Real.iSup_le min_le_sqrt (Real.sqrt_nonneg _)

/-! ### Integrals of products over distinct dice -/

lemma integral_dice {κ δ : Type*} [Fintype κ] [Fintype δ] (D : κ → δ)
    (hD : Function.Injective D) (g : κ → I → ℝ) :
    ∫ x : δ → I, ∏ k, g k (x (D k)) = ∏ k, ∫ u, g k u := by
  have h1 : ∀ x : δ → I, ∏ k, g k (x (D k)) = ∏ e, Function.extend D g (fun _ _ => 1) e (x e) :=
    fun x => Fintype.prod_of_injective D hD _ _
      (fun e he => by rw [Function.extend_apply' _ _ _ (by simpa using he)])
      (fun k => by rw [hD.extend_apply])
  simp_rw [h1]
  rw [integral_fintype_prod_volume_eq_prod]
  refine (Fintype.prod_of_injective D hD _ _ (fun e he => ?_) (fun k => ?_)).symm
  · rw [Function.extend_apply' _ _ _ (by simpa using he)]; simp
  · rw [hD.extend_apply]

/-- 1 if the die is below `a`, else 0. -/
noncomputable def low (a : I) (u : I) : ℝ := if u < a then 1 else 0

lemma low_meas (a : I) : Measurable (low a) :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const

lemma low_cases (a u : I) : low a u = 0 ∨ low a u = 1 := by unfold low; split_ifs <;> simp

lemma low_int (a : I) : Integrable (low a) :=
  Integrable.of_bound (low_meas a).aestronglyMeasurable 1
    (.of_forall fun u => by rcases low_cases a u with h | h <;> simp [h])

lemma integral_low (a : I) : ∫ u, low a u = a := by
  have : low a = (Iio a).indicator 1 := by ext u; simp [low, indicator]
  rw [this, integral_indicator_one measurableSet_Iio, Measure.real, unitInterval.volume_Iio]
  exact ENNReal.toReal_ofReal a.2.1

lemma integral_one_sub_low (a : I) : ∫ u, (1 - low a u) = 1 - a := by
  rw [integral_sub (integrable_const _) (low_int a), integral_low]; simp

/-! ### The trio and pairs strategy -/

section Trio

lemma fin_a : ∀ k l : Fin 3, (k+1 = l+1 ∧ k+2 = l+2 ∨ k+1 = l+2 ∧ k+2 = l+1) → k = l := by decide
lemma fin_b : ∀ k : Fin 3, k = k+1+1 ∨ k = k+1+2 := by decide
lemma fin_c : ∀ k : Fin 3, k = k+2+1 ∨ k = k+2+2 := by decide
lemma fin_d : ∀ l : Fin 2, l = 0 ∨ l = 1 := by decide

variable {m : ℕ} (P : Fin 3 ⊕ Fin m × Fin 2 ≃ ι)

/-- Trio die `k` is shared by the trio players other than `k`; pair `k` uses its own die. -/
def die : Fin 3 ⊕ Fin m → Die ι
  | .inl k => ⟨s(P (.inl (k+1)), P (.inl (k+2))), by
      simp only [Sym2.mk_isDiag_iff, P.injective.eq_iff, Sum.inl.injEq]
      revert k; decide⟩
  | .inr k => ⟨s(P (.inr (k, 0)), P (.inr (k, 1))), by simp [Sym2.mk_isDiag_iff]⟩

lemma die_injective : Function.Injective (die P) := by
  rintro (k | k) (l | l) h
  · have h' := congrArg Subtype.val h
    simp only [die, Sym2.eq_iff, P.injective.eq_iff, Sum.inl.injEq] at h'
    exact congrArg _ (fin_a k l h')
  · have h' := congrArg Subtype.val h
    simp [die, Sym2.eq_iff] at h'
  · have h' := congrArg Subtype.val h
    simp [die, Sym2.eq_iff] at h'
  · have h' := congrArg Subtype.val h
    simp [die, Sym2.eq_iff] at h'
    rw [h']

/-- A trio player says Heads iff neither of their two trio dice is below `a`;
a pair says Heads iff its die is below `p`. -/
noncomputable def play (a p : I) : Fin 3 ⊕ Fin m × Fin 2 → Rolls ι → ℝ
  | .inl k, x => (1 - low a (x (die P (.inl (k+1))))) * (1 - low a (x (die P (.inl (k+2)))))
  | .inr (k, _), x => low p (x (die P (.inr k)))

noncomputable def trio (a p : I) : Strategy ι where
  f i := play P a p (P.symm i)
  meas i := by
    rcases P.symm i with k | ⟨k, l⟩
    · exact (measurable_const.sub ((low_meas a).comp (measurable_pi_apply (die P (.inl (k+1)))))).mul
        (measurable_const.sub ((low_meas a).comp (measurable_pi_apply (die P (.inl (k+2))))))
    · exact (low_meas p).comp (measurable_pi_apply (die P (.inr k)))
  nonneg i x := by
    rcases P.symm i with k | ⟨k, l⟩
    · rcases low_cases a (x (die P (.inl (k+1)))) with h | h <;>
      rcases low_cases a (x (die P (.inl (k+2)))) with h' | h' <;> simp [play, h, h']
    · rcases low_cases p (x (die P (.inr k))) with h | h <;> simp [play, h]
  le_one i x := by
    rcases P.symm i with k | ⟨k, l⟩
    · rcases low_cases a (x (die P (.inl (k+1)))) with h | h <;>
      rcases low_cases a (x (die P (.inl (k+2)))) with h' | h' <;> simp [play, h, h']
    · rcases low_cases p (x (die P (.inr k))) with h | h <;> simp [play, h]
  sees i := by
    obtain ⟨j, rfl⟩ := P.surjective i
    rw [P.symm_apply_apply]
    intro x y h
    rcases j with k | ⟨k, l⟩
    · have h1 := h (die P (.inl (k+1))) (by
        simp only [die, mem_ofPred_eq, Sym2.mem_iff, P.injective.eq_iff, Sum.inl.injEq]
        exact fin_b k)
      have h2 := h (die P (.inl (k+2))) (by
        simp only [die, mem_ofPred_eq, Sym2.mem_iff, P.injective.eq_iff, Sum.inl.injEq]
        exact fin_c k)
      simp only [play, h1, h2]
    · have h1 := h (die P (.inr k)) (by
        simp only [die, mem_ofPred_eq, Sym2.mem_iff, P.injective.eq_iff, Sum.inr.injEq,
          Prod.mk.injEq, true_and]
        exact fin_d l)
      simp only [play, h1]

lemma heads_trio (a p : I) : heads (trio P a p) = (1 - (a:ℝ))^3 * (p:ℝ)^m := by
  have h : ∀ x : Rolls ι, ∏ i, (trio P a p).f i x =
      ∏ k, (Sum.elim (fun _ u => 1 - low a u) (fun _ u => low p u) :
        Fin 3 ⊕ Fin m → I → ℝ) k (x (die P k)) := by
    intro x
    rw [← P.prod_comp]
    simp only [trio, P.symm_apply_apply, Fintype.prod_sum_type, Fintype.prod_prod_type, play,
      Sum.elim_inl, Sum.elim_inr, Fin.prod_univ_two, Fin.prod_univ_three]
    congr 1
    · simp only [show (0:Fin 3)+1 = 1 from rfl, show (0:Fin 3)+2 = 2 from rfl,
        show (1:Fin 3)+1 = 2 from rfl, show (1:Fin 3)+2 = 0 from rfl,
        show (2:Fin 3)+1 = 0 from rfl, show (2:Fin 3)+2 = 1 from rfl]
      rcases low_cases a (x (die P (.inl 0))) with h0 | h0 <;>
      rcases low_cases a (x (die P (.inl 1))) with h1 | h1 <;>
      rcases low_cases a (x (die P (.inl 2))) with h2 | h2 <;> simp [h0, h1, h2]
    · refine Finset.prod_congr rfl fun k _ => ?_
      rcases low_cases p (x (die P (.inr k))) with h | h <;> simp [h]
  unfold heads
  simp_rw [h]
  rw [integral_dice _ (die_injective P)]
  simp [Fintype.prod_sum_type, integral_one_sub_low, integral_low]

lemma tails_trio (a p : I) :
    tails (trio P a p) = (3 * (a:ℝ)^2 - 2 * (a:ℝ)^3) * (1 - (p:ℝ))^m := by
  -- sum over which trio dice are required to be low
  let c : Fin 4 → ℝ := ![1, 1, 1, -2]
  let g : Fin 4 → Fin 3 ⊕ Fin m → I → ℝ := fun t =>
    Sum.elim (fun k u => if t.val = k.val then 1 else low a u) (fun _ u => 1 - low p u)
  have h : ∀ x : Rolls ι, ∏ i, (1 - (trio P a p).f i x) =
      ∑ t, c t * ∏ k, g t k (x (die P k)) := by
    intro x
    rw [← P.prod_comp]
    simp only [trio, P.symm_apply_apply, Fintype.prod_sum_type, Fintype.prod_prod_type, play, g, c,
      Sum.elim_inl, Sum.elim_inr, Fin.prod_univ_two, Fin.prod_univ_three, Fin.sum_univ_four]
    have hp : ∏ k : Fin m, (1 - low p (x (die P (.inr k)))) * (1 - low p (x (die P (.inr k)))) =
        ∏ k : Fin m, (1 - low p (x (die P (.inr k)))) := by
      refine Finset.prod_congr rfl fun k _ => ?_
      rcases low_cases p (x (die P (.inr k))) with h | h <;> simp [h]
    rw [hp]
    generalize ∏ k : Fin m, (1 - low p (x (die P (.inr k)))) = q
    simp only [show (0:Fin 3)+1 = 1 from rfl, show (0:Fin 3)+2 = 2 from rfl,
      show (1:Fin 3)+1 = 2 from rfl, show (1:Fin 3)+2 = 0 from rfl,
      show (2:Fin 3)+1 = 0 from rfl, show (2:Fin 3)+2 = 1 from rfl]
    rcases low_cases a (x (die P (.inl 0))) with h0 | h0 <;>
    rcases low_cases a (x (die P (.inl 1))) with h1 | h1 <;>
    rcases low_cases a (x (die P (.inl 2))) with h2 | h2 <;> simp [h0, h1, h2] <;> ring
  have gm : ∀ t k, Measurable (g t k) := by
    rintro t (k | k)
    · by_cases hk : t.val = k.val
      · simp only [g, Sum.elim_inl, hk, if_true]; exact measurable_const
      · simp only [g, Sum.elim_inl, hk, if_false]; exact low_meas a
    · exact measurable_const.sub (low_meas p)
  have gb : ∀ t k u, ‖g t k u‖ ≤ 1 := by
    rintro t (k | k) u
    · by_cases hk : t.val = k.val
      · simp [g, hk]
      · rcases low_cases a u with h | h <;> simp [g, hk, h]
    · rcases low_cases p u with h | h <;> simp [g, h]
  have hi : ∀ t, Integrable fun x : Rolls ι => c t * ∏ k, g t k (x (die P k)) := fun t =>
    (Integrable.of_bound (f := fun x : Rolls ι => ∏ k, g t k (x (die P k)))
      (Finset.measurable_prod _ fun k _ =>
      (gm t k).comp (measurable_pi_apply (die P k))).aestronglyMeasurable 1
      (.of_forall fun x => by
        rw [norm_prod]
        exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun k _ => gb t k _)).const_mul _
  unfold tails
  simp_rw [h]
  rw [integral_finsetSum _ fun t _ => hi t]
  simp_rw [integral_const_mul, integral_dice _ (die_injective P)]
  simp [Fintype.prod_sum_type, integral_one_sub_low, integral_low, g, c, Fin.sum_univ_four,
    Fin.prod_univ_three]
  ring

end Trio

/-! ### The even case -/

section Pairs

variable {m : ℕ} (P : Fin m × Fin 2 ≃ ι)

def pdie (k : Fin m) : Die ι :=
  ⟨s(P (k, 0), P (k, 1)), by simp [Sym2.mk_isDiag_iff]⟩

lemma pdie_injective : Function.Injective (pdie P) := by
  intro k l h
  have h' := congrArg Subtype.val h
  simp [pdie, Sym2.eq_iff] at h'
  exact h'

noncomputable def pairs (p : I) : Strategy ι where
  f i x := low p (x (pdie P (P.symm i).1))
  meas i := (low_meas p).comp (measurable_pi_apply _)
  nonneg i x := by rcases low_cases p (x (pdie P (P.symm i).1)) with h | h <;> simp [h]
  le_one i x := by rcases low_cases p (x (pdie P (P.symm i).1)) with h | h <;> simp [h]
  sees i := by
    obtain ⟨⟨k, l⟩, rfl⟩ := P.surjective i
    intro x y h
    have h1 := h (pdie P k) (by
      simp only [pdie, mem_ofPred_eq, Sym2.mem_iff, P.injective.eq_iff, Prod.mk.injEq, true_and]
      exact fin_d l)
    have e : pdie P (P.symm (P (k, l))).1 = pdie P k := by rw [P.symm_apply_apply]
    exact congrArg (low p) ((congrArg (fun d => (x d : I)) e).trans (h1.trans (congrArg (fun d => (y d : I)) e).symm))

lemma heads_pairs (p : I) : heads (pairs P p) = (p:ℝ)^m := by
  have h : ∀ x : Rolls ι, ∏ i, (pairs P p).f i x = ∏ k, low p (x (pdie P k)) := by
    intro x
    rw [← P.prod_comp]
    simp only [pairs, P.symm_apply_apply, Fintype.prod_prod_type, Fin.prod_univ_two]
    refine Finset.prod_congr rfl fun k _ => ?_
    rcases low_cases p (x (pdie P k)) with h | h <;> simp [h]
  unfold heads
  simp_rw [h]
  rw [integral_dice _ (pdie_injective P) (fun _ => low p)]
  simp [integral_low]

lemma tails_pairs (p : I) : tails (pairs P p) = (1 - (p:ℝ))^m := by
  have h : ∀ x : Rolls ι, ∏ i, (1 - (pairs P p).f i x) = ∏ k, (1 - low p (x (pdie P k))) := by
    intro x
    rw [← P.prod_comp]
    simp only [pairs, P.symm_apply_apply, Fintype.prod_prod_type, Fin.prod_univ_two]
    refine Finset.prod_congr rfl fun k _ => ?_
    rcases low_cases p (x (pdie P k)) with h | h <;> simp [h]
  unfold tails
  simp_rw [h]
  rw [integral_dice _ (pdie_injective P) (fun _ u => 1 - low p u)]
  simp [integral_one_sub_low]

end Pairs

/-- **Even case.** With 2m players the value is 2^(-m). -/
theorem value_even (m : ℕ) (hc : Fintype.card ι = 2 * m) : value ι = (1/2:ℝ)^m := by
  apply le_antisymm
  · refine value_le.trans (le_of_eq ?_)
    rw [hc, mul_comm, pow_mul, Real.sqrt_sq (by positivity)]
  · let P : Fin m × Fin 2 ≃ ι := Fintype.equivOfCardEq (by simp [hc, mul_comm])
    have h := le_value (pairs P ⟨1/2, by constructor <;> norm_num⟩)
    rw [heads_pairs, tails_pairs] at h
    norm_num at h ⊢
    exact h

/-! ### The odd case -/

/-- Moving the trio and the pairs in opposite directions improves both probabilities. -/
lemma rebalance (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hr : (1-a)^3 = 3*a^2 - 2*a^3) (m : ℕ)
    (hm : 1 ≤ m) :
    ∃ b p : ℝ, b ∈ Icc (0:ℝ) 1 ∧ p ∈ Icc (0:ℝ) 1 ∧
      (1-a)^3 * (1/2)^m < (1-b)^3 * p^m ∧ (1-a)^3 * (1/2)^m < (3*b^2 - 2*b^3) * (1-p)^m := by
  have h3 : 1/3 < a := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg ha ha, mul_nonneg (mul_nonneg ha ha) ha, mul_nonneg ha (sub_nonneg.2 h),
      mul_nonneg (mul_nonneg ha ha) (sub_nonneg.2 h)]
  have h1 : a < 1 := by
    rcases ha1.lt_or_eq with h | h
    · exact h
    · subst h; norm_num at hr
  set β := (1-a)^3 with hβ
  have hβ0 : 0 < β := by rw [hβ]; have : 0 < 1 - a := by linarith
                         positivity
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  -- slope of the pair probability: p = (1 + s t)/2 while b = a + t
  obtain ⟨s, hs1, hs2⟩ : ∃ s : ℝ, 3*(1-a)^2 < β * (m*s) ∧ β * (m*s) < 6*a*(1-a) := by
    obtain ⟨y, hy1, hy2⟩ := exists_between (show 3*(1-a)^2 < 6*a*(1-a) by nlinarith)
    refine ⟨y / (β * m), ?_, ?_⟩ <;>
    · have : β * (m * (y / (β * m))) = y := by field_simp
      rw [this]; assumption
  have key : ∀ (F : ℝ → ℝ) (F' : ℝ), HasDerivAt F F' 0 → 0 < F' →
      ∀ᶠ t in nhdsWithin 0 (Ioi 0), F 0 < F t := by
    intro F F' hF hpos
    have := (hF.tendsto_slope.mono_left (nhdsWithin_mono 0 fun t (ht : 0 < t) => ht.ne')).eventually
      (lt_mem_nhds hpos)
    filter_upwards [this, self_mem_nhdsWithin] with t ht ht0
    have ht0 : (0:ℝ) < t := ht0
    rw [slope_def_field, sub_zero] at ht
    have := (div_pos_iff_of_pos_right ht0).1 ht
    linarith
  have d1 : HasDerivAt (fun t : ℝ => (1-(a+t))^3 * (1+s*t)^m) (-3*(1-a)^2 + β*(m*s)) 0 := by
    have e1 : HasDerivAt (fun t : ℝ => 1-(a+t)) (-1) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).const_add a).const_sub 1
    have e2 : HasDerivAt (fun t : ℝ => 1+s*t) s 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).const_mul s).const_add 1
    refine ((e1.pow 3).mul (e2.pow m)).congr_deriv ?_
    simp [hβ]
  have d2 : HasDerivAt (fun t : ℝ => (3*(a+t)^2-2*(a+t)^3) * (1-s*t)^m)
      (6*a*(1-a) - β*(m*s)) 0 := by
    have e1 : HasDerivAt (fun t : ℝ => a+t) 1 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).const_add a
    have e2 : HasDerivAt (fun t : ℝ => 1-s*t) (-s) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).const_mul s).const_sub 1
    refine ((((e1.pow 2).const_mul 3).sub ((e1.pow 3).const_mul 2)).mul (e2.pow m)).congr_deriv ?_
    simp [← hr]; ring
  have small : ∀ᶠ t in nhdsWithin (0:ℝ) (Ioi 0), a + t < 1 ∧ -1 < s*t ∧ s*t < 1 := by
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    have c1 : Continuous fun t : ℝ => a + t := by fun_prop
    have c2 : Continuous fun t : ℝ => s * t := by fun_prop
    exact (c1.continuousAt.eventually (gt_mem_nhds (by simpa using h1))).and
      ((c2.continuousAt.eventually (lt_mem_nhds (by simp))).and
        (c2.continuousAt.eventually (gt_mem_nhds (by simp))))
  obtain ⟨t, ⟨⟨⟨ht1, ht2⟩, ht3, ht4, ht5⟩, ht0⟩⟩ := (((key _ _ d1 (by linarith)).and
    (key _ _ d2 (by linarith))).and small |>.and self_mem_nhdsWithin).exists
  have ht0 : (0:ℝ) < t := ht0
  have hpow : (0:ℝ) < (1/2)^m := by positivity
  refine ⟨a+t, (1+s*t)/2, ⟨by linarith, ht3.le⟩, ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · have e : (1-(a+t))^3 * ((1+s*t)/2)^m = ((1-(a+t))^3 * (1+s*t)^m) * (1/2)^m := by
      rw [show (1+s*t)/2 = (1+s*t)*(1/2) by ring, mul_pow]; ring
    rw [e]; refine mul_lt_mul_of_pos_right ?_ hpow
    simpa [hβ] using ht1
  · have e : (3*(a+t)^2-2*(a+t)^3) * (1-(1+s*t)/2)^m =
        ((3*(a+t)^2-2*(a+t)^3) * (1-s*t)^m) * (1/2)^m := by
      rw [show 1-(1+s*t)/2 = (1-s*t)*(1/2) by ring, mul_pow]; ring
    rw [e]; refine mul_lt_mul_of_pos_right ?_ hpow
    simpa [hr] using ht2

/-- **Odd case.** `β = (1-a)^3`, where `(1-a)^3 = 3a^2 - 2a^3`, is the source's three-player value.
With 2m+3 players, m ≥ 1, the value is strictly above the conjectured `β / 2^m`. -/
theorem value_odd_gt (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (hr : (1-a)^3 = 3*a^2 - 2*a^3) (m : ℕ)
    (hm : 1 ≤ m) (hc : Fintype.card ι = 2 * m + 3) : (1-a)^3 * (1/2)^m < value ι := by
  obtain ⟨b, p, hb, hp, h1, h2⟩ := rebalance a ha.1 ha.2 hr m hm
  let P : Fin 3 ⊕ Fin m × Fin 2 ≃ ι := Fintype.equivOfCardEq (by simp [hc]; ring)
  refine lt_of_lt_of_le ?_ (le_value (trio P ⟨b, hb⟩ ⟨p, hp⟩))
  rw [heads_trio, tails_trio]
  exact lt_min h1 h2

/-- The number `a` in `value_odd_gt` exists, so that theorem is not vacuous. -/
theorem exists_root : ∃ a ∈ Icc (0:ℝ) 1, (1-a)^3 = 3*a^2 - 2*a^3 := by
  have hc : ContinuousOn (fun a : ℝ => 3*a^2 - 2*a^3 - (1-a)^3) (Icc 0 1) := by fun_prop
  obtain ⟨a, ha, h⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) hc
    (show (0:ℝ) ∈ Icc _ _ by constructor <;> norm_num)
  exact ⟨a, ha, by simp only at h; linarith⟩

/-- The conjectured formula for odd numbers of players is false. -/
theorem conjecture_false : ¬ ∃ a ∈ Icc (0:ℝ) 1, (1-a)^3 = 3*a^2 - 2*a^3 ∧
    ∀ m : ℕ, value (Fin (2*m+3)) = (1-a)^3 * (1/2)^m := by
  rintro ⟨a, ha, hr, h⟩
  exact absurd (h 1) (value_odd_gt a ha hr 1 le_rfl (by simp)).ne'

/-! ### The paper's own strategies

In Definition 3 of the paper a player may not randomise alone: a strategy maps the dice the player
sees to Heads or Tails. Here that means every `f i` takes only the values 0 and 1. The results above
hold for these strategies too, so they do not depend on allowing extra randomness. -/

/-- Every player's answer is determined by the dice they see. -/
def Pure (S : Strategy ι) : Prop := ∀ i x, S.f i x = 0 ∨ S.f i x = 1

/-- The max min value as in the paper: the supremum over strategies without private randomness. -/
noncomputable def pureValue (ι : Type*) [Fintype ι] [DecidableEq ι] : ℝ :=
  ⨆ S : {S : Strategy ι // Pure S}, min (heads S.1) (tails S.1)

lemma le_pureValue (S : Strategy ι) (hS : Pure S) : min (heads S) (tails S) ≤ pureValue ι :=
  le_ciSup (f := fun S : {S : Strategy ι // Pure S} => min (heads S.1) (tails S.1))
    ⟨_, by rintro _ ⟨S, rfl⟩; exact min_le_sqrt S.1⟩ ⟨S, hS⟩

theorem pureValue_le : pureValue ι ≤ √((1/2:ℝ) ^ Fintype.card ι) :=
  Real.iSup_le (fun S => min_le_sqrt S.1) (Real.sqrt_nonneg _)

lemma trio_pure {m : ℕ} (P : Fin 3 ⊕ Fin m × Fin 2 ≃ ι) (a p : I) : Pure (trio P a p) := by
  intro i x
  change play P a p (P.symm i) x = 0 ∨ play P a p (P.symm i) x = 1
  rcases P.symm i with k | ⟨k, l⟩
  · rcases low_cases a (x (die P (.inl (k+1)))) with h | h <;>
    rcases low_cases a (x (die P (.inl (k+2)))) with h' | h' <;> simp [play, h, h']
  · exact low_cases p _

lemma pairs_pure {m : ℕ} (P : Fin m × Fin 2 ≃ ι) (p : I) : Pure (pairs P p) :=
  fun _ _ => low_cases p _

/-- **Even case, as in the paper.** With 2m players the value is 2^(-m). -/
theorem pureValue_even (m : ℕ) (hc : Fintype.card ι = 2 * m) : pureValue ι = (1/2:ℝ)^m := by
  apply le_antisymm
  · refine pureValue_le.trans (le_of_eq ?_)
    rw [hc, mul_comm, pow_mul, Real.sqrt_sq (by positivity)]
  · let P : Fin m × Fin 2 ≃ ι := Fintype.equivOfCardEq (by simp [hc, mul_comm])
    have h := le_pureValue _ (pairs_pure P ⟨1/2, by constructor <;> norm_num⟩)
    rw [heads_pairs, tails_pairs] at h
    norm_num at h ⊢
    exact h

/-- **Odd case, as in the paper.** For 2m+3 players, m ≥ 1, the conjectured value is exceeded. -/
theorem pureValue_odd_gt (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (hr : (1-a)^3 = 3*a^2 - 2*a^3) (m : ℕ)
    (hm : 1 ≤ m) (hc : Fintype.card ι = 2 * m + 3) : (1-a)^3 * (1/2)^m < pureValue ι := by
  obtain ⟨b, p, hb, hp, h1, h2⟩ := rebalance a ha.1 ha.2 hr m hm
  let P : Fin 3 ⊕ Fin m × Fin 2 ≃ ι := Fintype.equivOfCardEq (by simp [hc]; ring)
  refine lt_of_lt_of_le ?_ (le_pureValue _ (trio_pure P ⟨b, hb⟩ ⟨p, hp⟩))
  rw [heads_trio, tails_trio]
  exact lt_min h1 h2

/-- Conjecture 32 fails for every odd number of players from 5 on, whichever root `a` is used. -/
theorem conjecture32_false (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (hr : (1-a)^3 = 3*a^2 - 2*a^3) :
    ∀ m : ℕ, 1 ≤ m → pureValue (Fin (2*m+3)) ≠ (1/2)^m * (1-a)^3 := by
  intro m hm h
  have := pureValue_odd_gt (ι := Fin (2*m+3)) a ha hr m hm (by simp)
  rw [h, mul_comm] at this
  exact lt_irrefl _ this

end DiceyGames

#print axioms DiceyGames.value_even
#print axioms DiceyGames.value_odd_gt
#print axioms DiceyGames.conjecture_false
#print axioms DiceyGames.pureValue_even
#print axioms DiceyGames.conjecture32_false
