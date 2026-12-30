import InfoTheory.PaperProofs.MismatchMultiletterLMSupport.FiniteConverse
import InfoTheory.Bridge.FeketeAndCopyLemma

/-! Lemma 4: the multi-letter LM rates converge to their supremum. Blocks of length `k` are
repeated `m` times and the word is padded with a fixed letter. -/

open scoped BigOperators
open Filter Topology

namespace InfoTheory.PaperProofs.MismatchMultiletterLM

open InfoTheory.Bridge

section Marginals

variable {I J Y : Type*} [Fintype I] [Fintype J] [Fintype Y]

/-- The marginal of a finite product law on an injectively indexed set of coordinates. -/
theorem product_marginal [DecidableEq I] [DecidableEq J] [DecidableEq Y] (w : I → Y → ℝ)
    (hw : ∀ i, ∑ y, w i y = 1) (ι : J → I) (hι : Function.Injective ι) (g : (J → Y) → ℝ) :
    ∑ y : I → Y, (∏ i, w i (y i)) * g (fun j => y (ι j)) =
      ∑ z : J → Y, (∏ j, w (ι j) (z j)) * g z := by
  have hpoint (z : J → Y) :
      ∑ y : I → Y, (∏ i, w i (y i)) * (if (fun j => y (ι j)) = z then (1 : ℝ) else 0) =
        ∏ j, w (ι j) (z j) := by
    let ind (i : I) (v : Y) : ℝ := if ∀ j, ι j = i → v = z j then 1 else 0
    have hind (y : I → Y) : (if (fun j => y (ι j)) = z then (1 : ℝ) else 0) =
        ∏ i, ind i (y i) := by
      by_cases h : (fun j => y (ι j)) = z
      · rw [if_pos h]
        refine (Finset.prod_eq_one fun i _ => if_pos ?_).symm
        rintro j rfl
        exact congrFun h j
      · rw [if_neg h]
        obtain ⟨j, hj⟩ := Function.ne_iff.mp h
        exact (Finset.prod_eq_zero (Finset.mem_univ (ι j))
          (if_neg fun hall => hj (hall j rfl))).symm
    simp_rw [hind, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i v => w i v * ind i v)]
    refine (Fintype.prod_of_injective ι hι _ _ (fun i hi => ?_) fun j => ?_).symm
    · have h1 (v : Y) : ind i v = 1 := if_pos fun j hj => (hi ⟨j, hj⟩).elim
      simp_rw [h1, mul_one, hw]
    · have h2 (v : Y) : ind (ι j) v = if v = z j then 1 else 0 := by
        refine if_congr ⟨fun h => h j rfl, fun h j' hj' => ?_⟩ rfl rfl
        rw [hι hj', h]
      simp_rw [h2, mul_ite, mul_one, mul_zero]
      simp
  calc _ = ∑ y : I → Y, ∑ z : J → Y, (∏ i, w i (y i)) *
        (if (fun j => y (ι j)) = z then (1 : ℝ) else 0) * g z := by
        refine Finset.sum_congr rfl fun y _ => ?_
        simp [mul_ite, ite_mul]
    _ = _ := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul, hpoint]

end Marginals

section DataProcessing

variable {A B A' B' : Type*} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']

theorem mutualInfo_map_both_le (Q : ProbDist (A × B)) (f : A → A') (g : B → B') :
    mutualInfo (Q.map (fun ab => (f ab.1, g ab.2))) ≤ mutualInfo Q := by
  have h1 := mutualInfo_map_right_le Q g
  have h2 := mutualInfo_map_right_le ((Q.map (Prod.map id g)).map Prod.swap) f
  rw [mutualInfo_swap] at h2
  have h3 : ((Q.map (Prod.map id g)).map Prod.swap).map (Prod.map id f) =
      (Q.map (fun ab => (f ab.1, g ab.2))).map Prod.swap := by
    rw [map_comp_eq, map_comp_eq, map_comp_eq]
    rfl
  rw [h3, mutualInfo_swap] at h2
  exact h2.trans h1

theorem snd_sum_mul (P : ProbDist (A × B)) (f : B → ℝ) :
    ∑ ab, P.pmf ab * f ab.2 = ∑ b, P.snd.pmf b * f b := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [ProbDist.snd, Finset.sum_mul]

/-- Two laws agree if they give all functions the same mean. -/
theorem probDist_ext_mean {P Q : ProbDist A} (h : ∀ f : A → ℝ, ∑ a, P.pmf a * f a =
    ∑ a, Q.pmf a * f a) : P = Q := by
  classical
  refine probDist_ext fun a => ?_
  simpa using h fun b => if b = a then 1 else 0

theorem fst_map_pair (Q : ProbDist (A × B)) (f : A → A') (g : B → B') :
    (Q.map (fun ab => (f ab.1, g ab.2))).fst = Q.fst.map f := by
  refine probDist_ext_mean fun h => ?_
  rw [← fst_sum_mul, sum_map_mul Q (fun ab => (f ab.1, g ab.2)) (fun cd => h cd.1),
    sum_map_mul Q.fst f h, ← fst_sum_mul Q (fun a => h (f a))]

theorem snd_map_pair (Q : ProbDist (A × B)) (f : A → A') (g : B → B') :
    (Q.map (fun ab => (f ab.1, g ab.2))).snd = Q.snd.map g := by
  refine probDist_ext_mean fun h => ?_
  rw [← snd_sum_mul, sum_map_mul Q (fun ab => (f ab.1, g ab.2)) (fun cd => h cd.2),
    sum_map_mul Q.snd g h, ← snd_sum_mul Q (fun b => h (g b))]

end DataProcessing

variable {X Y : Type*} [Fintype X] [Fintype Y]

section Blocks

variable {m k r n : ℕ} (e : (Fin m × Fin k) ⊕ Fin r ≃ Fin n)

/-- The `j`-th block of a word. -/
def block {Z : Type*} (j : Fin m) (x : Fin n → Z) : Fin k → Z := fun i => x (e (Sum.inl (j, i)))

/-- The word with given blocks and a constant padding letter. -/
def glue (x₀ : X) (b : Fin m → Fin k → X) : Fin n → X := fun t =>
  Sum.elim (fun ji : Fin m × Fin k => b ji.1 ji.2) (fun _ => x₀) (e.symm t)

theorem block_glue (x₀ : X) (b : Fin m → Fin k → X) (j : Fin m) :
    block e j (glue e x₀ b) = b j := by
  funext i
  simp [block, glue]

theorem glue_pad (x₀ : X) (b : Fin m → Fin k → X) (i : Fin r) :
    glue e x₀ b (e (Sum.inr i)) = x₀ := by simp [glue]

theorem wordScore_blocks (s : X → Y → ℝ) (x : Fin n → X) (y : Fin n → Y) :
    wordScore s x y = (∑ j, wordScore s (block e j x) (block e j y)) +
      ∑ i, s (x (e (Sum.inr i))) (y (e (Sum.inr i))) := by
  unfold wordScore
  rw [← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl

/-- The padded product input. -/
noncomputable def paddedInput (x₀ : X) (P : ProbDist (Fin k → X)) : ProbDist (Fin n → X) :=
  (iidDist P m).map (glue e x₀)

/-- Each block of the true law of the padded input is the `k`-letter law. -/
theorem true_block_mean (W : DMC X Y) (x₀ : X) (P : ProbDist (Fin k → X)) (j : Fin m)
    (f : (Fin k → X) → (Fin k → Y) → ℝ) :
    ∑ ab, ((W.power n).joint (paddedInput e x₀ P)).pmf ab * f (block e j ab.1) (block e j ab.2) =
      ∑ ab, ((W.power k).joint P).pmf ab * f ab.1 ab.2 := by
  classical
  have hinner (x : Fin n → X) :
      ∑ y, (W.power n).trans x y * f (block e j x) (block e j y) =
        ∑ z, (W.power k).trans (block e j x) z * f (block e j x) z :=
    product_marginal (fun t => W.trans (x t)) (fun t => W.sum_one _)
      (fun i : Fin k => e (Sum.inl (j, i)))
      (fun a b h => by simpa using e.injective h) (f (block e j x))
  simp only [Fintype.sum_prod_type, DMC.joint, mul_assoc, ← Finset.mul_sum]
  simp_rw [hinner]
  unfold paddedInput
  rw [sum_map_mul (iidDist P m) (glue e x₀)
    (fun x => ∑ z, (W.power k).trans (block e j x) z * f (block e j x) z)]
  simp_rw [block_glue]
  exact iidDist_sum_coord P (fun x => ∑ z, (W.power k).trans x z * f x z) j

/-- The padding letters are constant almost surely, so their score depends on the output
marginal alone. -/
theorem pad_mean_eq (W : DMC X Y) (s : X → Y → ℝ) (x₀ : X) (P : ProbDist (Fin k → X))
    (Q : ProbDist ((Fin n → X) × (Fin n → Y))) (hQ : Q.fst = paddedInput e x₀ P) :
    ∑ ab, Q.pmf ab * ∑ i, s (ab.1 (e (Sum.inr i))) (ab.2 (e (Sum.inr i))) =
      ∑ y, Q.snd.pmf y * ∑ i, s x₀ (y (e (Sum.inr i))) := by
  classical
  rw [← snd_sum_mul]
  refine Finset.sum_congr rfl fun ab _ => ?_
  by_cases h : Q.pmf ab = 0
  · simp [h]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpos : (paddedInput e x₀ P).pmf ab.1 ≠ 0 := by
    rw [← hQ]
    exact fun h0 => h (le_antisymm (h0 ▸ Known.pmf_le_fst Q ab.1 ab.2) (Q.nonneg ab))
  unfold paddedInput at hpos
  rw [map_pmf_eq] at hpos
  obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos
  have hg : glue e x₀ b = ab.1 := by
    by_contra hne
    exact hb (by rw [if_neg hne, mul_zero])
  rw [← hg, glue_pad]

/-- Repeating a `k`-block `m` times: `I_LM(P_n; W^n) ≥ m I_LM(P; W^k)`. -/
theorem lmRate_padded (hm : 0 < m) (W : DMC X Y) (s : X → Y → ℝ) (x₀ : X)
    (P : ProbDist (Fin k → X)) :
    m * lmRate (W.power k) (wordScore s) P ≤
      lmRate (W.power n) (wordScore s) (paddedInput e x₀ P) := by
  classical
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine le_lmRate _ _ _ fun Q hQ => ?_
  set T := (W.power n).joint (paddedInput e x₀ P) with hT
  let blocksX : (Fin n → X) → Fin m → Fin k → X := fun x j => block e j x
  let blocksY : (Fin n → Y) → Fin m → Fin k → Y := fun y j => block e j y
  let J := Q.map (fun ab => (blocksX ab.1, blocksY ab.2))
  let Qj (j : Fin m) := J.map (fun xy => (xy.1 j, xy.2 j))
  have hmean (j : Fin m) (f : (Fin k → X) → (Fin k → Y) → ℝ) :
      ∑ cd, (Qj j).pmf cd * f cd.1 cd.2 =
        ∑ ab, Q.pmf ab * f (block e j ab.1) (block e j ab.2) := by
    simp only [Qj, J]
    rw [sum_map_mul _ (fun xy : (Fin m → Fin k → X) × (Fin m → Fin k → Y) => (xy.1 j, xy.2 j))
      (fun cd => f cd.1 cd.2), sum_map_mul Q (fun ab => (blocksX ab.1, blocksY ab.2))
      (fun xy => f (xy.1 j) (xy.2 j))]
  have hJfst : J.fst = iidDist P m := by
    refine (fst_map_pair Q blocksX blocksY).trans ?_
    rw [hQ.fst]
    unfold paddedInput
    refine probDist_ext_mean fun f => ?_
    rw [sum_map_mul, sum_map_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 2
    funext j
    exact block_glue e x₀ b j
  have hQjfst (j : Fin m) : (Qj j).fst = P := by
    refine probDist_ext_mean fun f => ?_
    rw [← fst_sum_mul, hmean j (fun x _ => f x), fst_sum_mul Q (fun x => f (block e j x)), hQ.fst]
    unfold paddedInput
    rw [sum_map_mul (iidDist P m) (glue e x₀) (fun x => f (block e j x))]
    simp_rw [block_glue]
    exact iidDist_sum_coord P f j
  have hQjsnd (j : Fin m) : (Qj j).snd = ((W.power k).joint P).snd := by
    refine probDist_ext_mean fun f => ?_
    rw [← snd_sum_mul, hmean j (fun _ y => f y), snd_sum_mul Q (fun y => f (block e j y)), hQ.snd,
      ← snd_sum_mul, true_block_mean e W x₀ P j (fun _ y => f y), snd_sum_mul]
  let w : ProbDist (Fin m) := ProbDist.uniform
  have hw (j : Fin m) : w.pmf j = 1 / m := by simp [w, ProbDist.uniform]
  let mix := mixtureDist w Qj
  have hmixmean (f : (Fin k → X) × (Fin k → Y) → ℝ) :
      ∑ cd, mix.pmf cd * f cd = 1 / (m : ℝ) * ∑ j, ∑ cd, (Qj j).pmf cd * f cd := by
    simp only [mix, mixtureDist, Finset.sum_mul, hw]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum]
  have havg (v : ℝ) : 1 / (m : ℝ) * ∑ _j : Fin m, v = v := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hmix : LMFeasible (W.power k) (wordScore s) P mix := by
    refine ⟨probDist_ext_mean fun f => ?_, probDist_ext_mean fun f => ?_, ?_⟩
    · rw [← fst_sum_mul, hmixmean]
      simp_rw [fst_sum_mul, hQjfst]
      exact havg _
    · rw [← snd_sum_mul, hmixmean]
      simp_rw [snd_sum_mul, hQjsnd]
      exact havg _
    · rw [hmixmean]
      simp_rw [hmean]
      have hscore := hQ.score
      have hsplit (R : ProbDist ((Fin n → X) × (Fin n → Y))) :
          ∑ ab, R.pmf ab * wordScore s ab.1 ab.2 =
            (∑ j, ∑ ab, R.pmf ab * wordScore s (block e j ab.1) (block e j ab.2)) +
              ∑ ab, R.pmf ab * ∑ i, s (ab.1 (e (Sum.inr i))) (ab.2 (e (Sum.inr i))) := by
        simp_rw [wordScore_blocks e s, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        exact Finset.sum_comm
      rw [hsplit, hsplit, pad_mean_eq e W s x₀ P Q hQ.fst, hQ.snd,
        pad_mean_eq e W s x₀ P T (joint_fst _ _), add_le_add_iff_right] at hscore
      have htrue := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin m)) = Finset.univ)
        fun j _ => true_block_mean e W x₀ P j (wordScore s)
      replace hscore := htrue.symm.trans_le hscore
      rw [← havg (∑ ab, ((W.power k).joint P).pmf ab * wordScore s ab.1 ab.2)]
      exact mul_le_mul_of_nonneg_left hscore (by positivity)
  have h1 := lmRate_le (W.power k) (wordScore s) P hmix
  have h2 := mutualInfo_mixture_le w Qj P hQjfst
  have h3 := iid_sum_mutualInfo_le P m J hJfst
  have h4 := mutualInfo_map_both_le Q blocksX blocksY
  have h5 : (m : ℝ) * mutualInfo mix ≤ mutualInfo Q := by
    simp_rw [hw, ← Finset.mul_sum] at h2
    have h6 : (m : ℝ) * mutualInfo mix ≤ ∑ j, mutualInfo (Qj j) := by
      have := mul_le_mul_of_nonneg_left h2 hm'.le
      rwa [← mul_assoc, mul_one_div_cancel hm'.ne', one_mul] at this
    exact h6.trans (h3.trans h4)
  have h7 := mul_le_mul_of_nonneg_left h5 (Real.log_pos one_lt_two).le
  calc (m : ℝ) * lmRate (W.power k) (wordScore s) P ≤ m * miNats mix :=
        mul_le_mul_of_nonneg_left h1 hm'.le
    _ = Real.log 2 * (m * mutualInfo mix) := by unfold miNats; ring
    _ ≤ _ := h7

end Blocks

/-- Lemma 4, first part: `C_LM^(n) ≥ (k ⌊n/k⌋ / n) C_LM^(k)`. -/
theorem kLetterLM_ge_of_block [Nonempty X] (W : DMC X Y) {q : X → Y → ℝ}
    (hq : ∀ x y, 0 < q x y) {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ((k * (n / k) : ℕ) : ℝ) / n * kLetterLM W q k ≤ kLetterLM W q n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rcases Nat.eq_zero_or_pos (n / k) with h0 | hm
  · rw [h0]
    simpa using kLetterLM_nonneg W q n
  let e : (Fin (n / k) × Fin k) ⊕ Fin (n % k) ≃ Fin n := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [mul_comm]
    exact Nat.div_add_mod n k)
  have hsup : ((n / k : ℕ) : ℝ) * lmCapacity (W.power k) (wordScore (logMetric q)) ≤
      lmCapacity (W.power n) (wordScore (logMetric q)) := by
    have hm' : (0 : ℝ) < ((n / k : ℕ) : ℝ) := Nat.cast_pos.mpr hm
    rw [mul_comm, ← le_div_iff₀ hm']
    refine csSup_le ⟨_, ProbDist.uniform, rfl⟩ ?_
    rintro _ ⟨P, rfl⟩
    rw [le_div_iff₀ hm', mul_comm]
    exact (lmRate_padded e hm W (logMetric q) (Classical.arbitrary X) P).trans
      (lmRate_le_lmCapacity _ _ _)
  unfold kLetterLM
  rw [logWordMetric_eq hq, logWordMetric_eq hq, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hn'.le
  refine le_trans (le_of_eq ?_) hsup
  push_cast
  field_simp

theorem exists_lt_kLetterLM [Nonempty X] {W : DMC X Y} {q : X → Y → ℝ} {a : ℝ}
    (h : a < multiLetterLM W q) : ∃ k ≥ 1, a < kLetterLM W q k := by
  have hne : ({r | ∃ k ≥ 1, r = kLetterLM W q k} : Set ℝ).Nonempty :=
    ⟨kLetterLM W q 1, 1, le_rfl, rfl⟩
  obtain ⟨_, ⟨k, hk, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne h
  exact ⟨k, hk, hlt⟩

theorem multiLetterLM_le [Nonempty X] {W : DMC X Y} {q : X → Y → ℝ} {b : ℝ}
    (h : ∀ k ≥ 1, kLetterLM W q k ≤ b) : multiLetterLM W q ≤ b := by
  have hne : ({r | ∃ k ≥ 1, r = kLetterLM W q k} : Set ℝ).Nonempty :=
    ⟨kLetterLM W q 1, 1, le_rfl, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨k, hk, rfl⟩
  exact h k hk

/-- Lemma 4, second part: `lim_n C_LM^(n) = sup_k C_LM^(k)`. -/
theorem kLetterLM_tendsto [Nonempty X] (W : DMC X Y) {q : X → Y → ℝ}
    (hq : ∀ x y, 0 < q x y) :
    Tendsto (kLetterLM W q) atTop (𝓝 (multiLetterLM W q)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨k, hk, hlt⟩ := exists_lt_kLetterLM ha
    have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hlim : Tendsto (fun n : ℕ => (1 - (k : ℝ) / n) * kLetterLM W q k) atTop
        (𝓝 ((1 - 0) * kLetterLM W q k)) :=
      (tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (k : ℝ))).mul_const _
    rw [sub_zero, one_mul] at hlim
    filter_upwards [hlim.eventually_const_lt hlt, eventually_ge_atTop 1] with n h1 hn
    refine h1.trans_le (le_trans ?_ (kLetterLM_ge_of_block W hq hk hn))
    refine mul_le_mul_of_nonneg_right ?_ (kLetterLM_nonneg W q k)
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [le_div_iff₀ hn', sub_mul, one_mul, div_mul_cancel₀ _ hn'.ne', sub_le_iff_le_add]
    have h := Nat.div_add_mod n k
    have hlt' := Nat.mod_lt n (show 0 < k from hk)
    have : n ≤ k * (n / k) + k := by omega
    exact_mod_cast this
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (kLetterLM_le_multiLetterLM W q hn).trans_lt ha

end InfoTheory.PaperProofs.MismatchMultiletterLM
