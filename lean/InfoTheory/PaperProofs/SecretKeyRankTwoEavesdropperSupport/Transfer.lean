import InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropperSupport.CitedInputs

/-!
# Lemma 5 (transfer of positivity) and local channels

* `secretKeyCapacity_code_le`: the source `(K_A, K_B, (Zⁿ, F))` produced by a protocol of
  blocklength `n` has capacity at most `n S(X;Y‖Z)` (given `GA_blocks`, `GA_publicMessage`,
  `GA_randomize`).
* `pos_of_ggkPositive`: **Lemma 5**, positivity in the GGK sense implies `S > 0`.
* `secretKeyCapacity_channel_le`: local channels `X → X'`, `Y → Y'` do not increase the capacity.
-/

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropper

open InfoTheory InfoTheory.Bridge InfoTheory.Solutions.IntrinsicVsSecretKeyGap

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

section Code

variable (P : ProbDist (X × Y × Z)) {n r kK kM kRA kRB : ℕ}
  (Pa : ProbDist (Fin kRA)) (Pb : ProbDist (Fin kRB))
  (aliceMsg : (t : ℕ) → (Fin n → X) → Fin kRA → (Fin t → Fin kM) → Fin kM)
  (bobMsg : (t : ℕ) → (Fin n → Y) → Fin kRB → (Fin t → Fin kM) → Fin kM)
  (keyA : (Fin n → X) → Fin kRA → (Fin r → Fin kM) → Fin kK)
  (keyB : (Fin n → Y) → Fin kRB → (Fin r → Fin kM) → Fin kK)

/-- Append a symbol to a transcript (as in Core's `publicDiscussionTranscript`). -/
def snocT {t kM : ℕ} (T : Fin t → Fin kM) (m : Fin kM) : Fin (t + 1) → Fin kM :=
  fun i => if h : i.1 < t then T ⟨i.1, h⟩ else m

/-- Split the last symbol off a transcript held together with `Zⁿ`. -/
def unsnocE {W : Type*} {t kM : ℕ} (q : W × (Fin (t + 1) → Fin kM)) :
    (W × (Fin t → Fin kM)) × Fin kM :=
  ((q.1, fun i => q.2 ⟨i.1, by omega⟩), q.2 ⟨t, by omega⟩)

/-- The source after `t` rounds. -/
noncomputable def stageSource (t : ℕ) :
    ProbDist (((Fin n → X) × Fin kRA × (Fin t → Fin kM)) ×
      ((Fin n → Y) × Fin kRB × (Fin t → Fin kM)) × ((Fin n → Z) × (Fin t → Fin kM))) :=
  (skrFull P n kRA kRB Pa Pb).map fun w =>
    ((fun i => (w.1 i).1, w.2.1, skrTrW aliceMsg bobMsg t w),
      (fun i => (w.1 i).2.1, w.2.2, skrTrW aliceMsg bobMsg t w),
      (fun i => (w.1 i).2.2, skrTrW aliceMsg bobMsg t w))

lemma stage_zero (h1 : GA_blocks) (h5 : GA_randomize) (hn : 1 ≤ n) :
    secretKeyCapacity (stageSource P (n := n) Pa Pb aliceMsg bobMsg 0) ≤
      n * secretKeyCapacity P := by
  refine le_trans ?_ (h1 X Y Z P n hn)
  refine le_trans ?_ (h5 _ _ _ _ _ (blockSource P n) Pa Pb)
  have h := secretKeyCapacity_map_le (randomized (blockSource P n) Pa Pb)
    (fun x : (Fin n → X) × Fin kRA => (x.1, x.2, (fun i => Fin.elim0 i : Fin 0 → Fin kM)))
    (fun y : (Fin n → Y) × Fin kRB => (y.1, y.2, (fun i => Fin.elim0 i : Fin 0 → Fin kM)))
    (fun z : Fin n → Z => (z, (fun i => Fin.elim0 i : Fin 0 → Fin kM))) Prod.fst fun _ => rfl
  refine le_of_eq_of_le (congrArg secretKeyCapacity ?_) h
  unfold randomized blockSource stageSource skrFull
  rw [prod_map_fst, map_comp_eq, map_comp_eq]
  rfl

lemma stage_succ (h2 : GA_publicMessage) (t : ℕ) :
    secretKeyCapacity (stageSource P (n := n) Pa Pb aliceMsg bobMsg (t + 1)) ≤
      secretKeyCapacity (stageSource P (n := n) Pa Pb aliceMsg bobMsg t) := by
  classical
  set S := stageSource P (n := n) Pa Pb aliceMsg bobMsg t with hS
  -- merging the announced symbol into the transcript is a local operation, invertible for Eve
  have hinv : ∀ z : ((Fin n → Z) × (Fin t → Fin kM)) × Fin kM,
      unsnocE (z.1.1, snocT z.1.2 z.2) = z := by
    intro z
    refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) ?_
    · simp [unsnocE, snocT]
    · simp [unsnocE, snocT]
  by_cases ht : t % 2 = 0
  · have ha := (h2 _ _ _ (Fin kM) S).1 (fun x => aliceMsg t x.1 x.2.1 x.2.2)
    refine le_trans ?_ ha
    have h := secretKeyCapacity_map_le (announceA S fun x => aliceMsg t x.1 x.2.1 x.2.2)
      (fun x => (x.1.1, x.1.2.1, snocT x.1.2.2 x.2))
      (fun y => (y.1.1, y.1.2.1, snocT y.1.2.2 y.2))
      (fun z => (z.1.1, snocT z.1.2 z.2)) unsnocE hinv
    refine le_of_eq_of_le (congrArg secretKeyCapacity ?_) h
    rw [hS]
    unfold announceA stageSource
    rw [map_comp_eq, map_comp_eq]
    congr 1
    funext w
    have hT : skrTrW aliceMsg bobMsg (t + 1) w = snocT (skrTrW aliceMsg bobMsg t w)
        (aliceMsg t (fun i => (w.1 i).1) w.2.1 (skrTrW aliceMsg bobMsg t w)) := by
      unfold skrTrW snocT
      simp only [publicDiscussionTranscript, if_pos ht]
    simp only [Function.comp, hT]
  · have ha := (h2 _ _ _ (Fin kM) S).2 (fun y => bobMsg t y.1 y.2.1 y.2.2)
    refine le_trans ?_ ha
    have h := secretKeyCapacity_map_le (announceB S fun y => bobMsg t y.1 y.2.1 y.2.2)
      (fun x => (x.1.1, x.1.2.1, snocT x.1.2.2 x.2))
      (fun y => (y.1.1, y.1.2.1, snocT y.1.2.2 y.2))
      (fun z => (z.1.1, snocT z.1.2 z.2)) unsnocE hinv
    refine le_of_eq_of_le (congrArg secretKeyCapacity ?_) h
    rw [hS]
    unfold announceB stageSource
    rw [map_comp_eq, map_comp_eq]
    congr 1
    funext w
    have hT : skrTrW aliceMsg bobMsg (t + 1) w = snocT (skrTrW aliceMsg bobMsg t w)
        (bobMsg t (fun i => (w.1 i).2.1) w.2.2 (skrTrW aliceMsg bobMsg t w)) := by
      unfold skrTrW snocT
      simp only [publicDiscussionTranscript, if_neg ht]
    simp only [Function.comp, hT]

/-- The source `(K_A, K_B, (Zⁿ, F))` produced by a protocol. -/
noncomputable def keySource : ProbDist (Fin kK × Fin kK × ((Fin n → Z) × (Fin r → Fin kM))) :=
  (skrFull P n kRA kRB Pa Pb).map fun w =>
    (skrKAW aliceMsg bobMsg keyA w, skrKBW aliceMsg bobMsg keyB w,
      ((fun i => (w.1 i).2.2), skrTrW aliceMsg bobMsg r w))

/-- **Protocols do not create secret-key capacity**: `S(K_A; K_B ‖ Zⁿ F) ≤ n S(X; Y ‖ Z)`. -/
theorem secretKeyCapacity_code_le (h1 : GA_blocks) (h2 : GA_publicMessage) (h5 : GA_randomize)
    (hn : 1 ≤ n) :
    secretKeyCapacity (keySource P Pa Pb aliceMsg bobMsg keyA keyB) ≤ n * secretKeyCapacity P := by
  have hst : ∀ t, secretKeyCapacity (stageSource P (n := n) Pa Pb aliceMsg bobMsg t) ≤
      n * secretKeyCapacity P := by
    intro t
    induction t with
    | zero => exact stage_zero P Pa Pb aliceMsg bobMsg h1 h5 hn
    | succ t ih => exact (stage_succ P Pa Pb aliceMsg bobMsg h2 t).trans ih
  refine le_trans ?_ (hst r)
  have h := secretKeyCapacity_map_le (stageSource P (n := n) Pa Pb aliceMsg bobMsg r)
    (fun x => keyA x.1 x.2.1 x.2.2) (fun y => keyB y.1 y.2.1 y.2.2) (fun z => z) (fun z => z)
    fun _ => rfl
  refine le_of_eq_of_le (congrArg secretKeyCapacity ?_) h
  unfold stageSource keySource
  rw [map_comp_eq]
  rfl

end Code

/-! ## Lemma 5 -/

/-- The slack `θ(δ) = (1 − δ)R − δ − δ² − h(δ)` is positive for some small `δ`. -/
lemma exists_delta {R : ℝ} (hR : 0 < R) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < (1 - δ) * R - δ - δ ^ 2 - Real.binEntropy δ / Real.log 2 := by
  have hc : Continuous fun δ : ℝ => (1 - δ) * R - δ - δ ^ 2 - Real.binEntropy δ / Real.log 2 := by
    have := Real.binEntropy_continuous
    fun_prop
  have h0 : 0 < (fun δ : ℝ => (1 - δ) * R - δ - δ ^ 2 - Real.binEntropy δ / Real.log 2) 0 := by
    simpa using hR
  have ev : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 < (1 - δ) * R - δ - δ ^ 2 - Real.binEntropy δ / Real.log 2 :=
    ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_const_lt h0
  have ev2 : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), δ < 1 / 2 :=
    (continuous_id.tendsto (0 : ℝ) |>.mono_left nhdsWithin_le_nhds).eventually_lt_const
      (by norm_num)
  obtain ⟨δ, ⟨h1, h2⟩, h3⟩ := ((ev.and ev2).and self_mem_nhdsWithin).exists
  exact ⟨δ, h3, h2.le, h1⟩

/-- **Lemma 5.** If the capacity is positive in the GGK sense, then `S(X;Y‖Z) > 0`. -/
theorem pos_of_ggkPositive (h1 : GA_blocks) (h2 : GA_publicMessage) (h5 : GA_randomize)
    (h4 : MW_oneWay) (P : ProbDist (X × Y × Z)) (hP : GGKPositive P) :
    0 < secretKeyCapacity P := by
  classical
  obtain ⟨R, hR, hcode⟩ := hP
  obtain ⟨δ, hδ0, hδ1, hθ⟩ := exists_delta hR
  obtain ⟨n, hn, r, kK, kM, kRA, kRB, Pa, Pb, aliceMsg, bobMsg, keyA, keyB, hkK, herr, hunif, hsec,
    hrate⟩ := hcode δ hδ0
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set F := skrFull P n kRA kRB Pa Pb with hF
  have hle := secretKeyCapacity_code_le P Pa Pb aliceMsg bobMsg keyA keyB h1 h2 h5 hn
  have hmw := (h4 _ _ _ (keySource P Pa Pb aliceMsg bobMsg keyA keyB)).1
  have e1 : (keySource P Pa Pb aliceMsg bobMsg keyA keyB).map (fun w => (w.1, w.2.1)) =
      F.map fun w => (skrKAW aliceMsg bobMsg keyA w, skrKBW aliceMsg bobMsg keyB w) := by
    unfold keySource; rw [map_comp_eq]; rfl
  have e2 : (keySource P Pa Pb aliceMsg bobMsg keyA keyB).map (fun w => (w.1, w.2.2)) =
      F.map fun w => (skrKAW aliceMsg bobMsg keyA w,
        ((fun i => (w.1 i).2.2), skrTrW aliceMsg bobMsg r w)) := by
    unfold keySource; rw [map_comp_eq]; rfl
  rw [e1, e2, mutualInfo_eq_sub, fst_map'] at hmw
  -- Fano
  have : Nonempty (Fin kK) := ⟨⟨0, hkK⟩⟩
  set PK := F.map fun w => (skrKAW aliceMsg bobMsg keyA w, skrKBW aliceMsg bobMsg keyB w) with hPK
  have hfano := fano_inequality_card PK id
  rw [Fintype.card_fin] at hfano
  have hpe : estErrorProb PK id ≤ δ := by
    rw [hPK, ivsk_estErr_map]
    refine le_of_eq_of_le (Finset.sum_congr rfl fun w _ => ?_) herr
    exact if_congr ne_comm rfl rfl
  have hpe0 := estErrorProb_nonneg PK id
  have hlog : 0 ≤ log2 (kK : ℝ) := by
    have : (1 : ℝ) ≤ kK := by exact_mod_cast hkK
    exact div_nonneg (Real.log_nonneg this) (Real.log_pos one_lt_two).le
  have hh : binaryEntropy (estErrorProb PK id) ≤ Real.binEntropy δ / Real.log 2 := by
    rw [Known.binaryEntropy_eq_binEntropy_div hpe0 (by linarith)]
    refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
    exact Real.binEntropy_strictMonoOn.monotoneOn ⟨hpe0, by rw [inv_eq_one_div]; linarith⟩
      ⟨hδ0.le, by rw [inv_eq_one_div]; linarith⟩ hpe
  have hh0 : 0 ≤ Real.binEntropy δ / Real.log 2 :=
    div_nonneg (Real.binEntropy_nonneg hδ0.le (by linarith)) (Real.log_pos one_lt_two).le
  have hpl := mul_le_mul_of_nonneg_right hpe hlog
  set H := shannonEntropy (F.map (skrKAW aliceMsg bobMsg keyA)) with hH
  change H - condEntropy PK - _ ≤ _ at hmw
  have hδL : δ * log2 (kK : ℝ) ≤ δ * (H + n * δ) := mul_le_mul_of_nonneg_left (by linarith) hδ0.le
  have hHR : (1 - δ) * (n * R) ≤ (1 - δ) * H := mul_le_mul_of_nonneg_left hrate (by linarith)
  set hb := Real.binEntropy δ / Real.log 2
  have hnh : hb ≤ n * hb := le_mul_of_one_le_left hh0 hn'
  have hG : (n : ℝ) * ((1 - δ) * R - δ - δ ^ 2 - hb) ≤ n * secretKeyCapacity P := by
    nlinarith
  have hpos : 0 < (n : ℝ) * ((1 - δ) * R - δ - δ ^ 2 - hb) := mul_pos (by linarith) hθ
  exact (mul_pos_iff_of_pos_left (by linarith)).1 (lt_of_lt_of_le hpos hG)

/-! ## Local channels -/

section LocalChannels

/-- The random-function representation of a channel: independent outputs for all inputs. -/
noncomputable def randFun {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] (T : DMC A B) :
    ProbDist (A → B) where
  pmf m := ∏ a, T.trans a (m a)
  nonneg m := Finset.prod_nonneg fun a _ => T.nonneg _ _
  sum_one := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun a _ => T.sum_one a

lemma randFun_marg {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (T : DMC A B) (a : A) (b : B) :
    (∑ m : A → B, if m a = b then (randFun T).pmf m else 0) = T.trans a b := by
  have h1 : ∀ m : A → B, (if m a = b then (randFun T).pmf m else 0) =
      ∏ a', if a' = a then (if m a' = b then T.trans a' (m a') else 0) else T.trans a' (m a') := by
    intro m
    show (if m a = b then ∏ a', T.trans a' (m a') else 0) = _
    split_ifs with h
    · refine Finset.prod_congr rfl fun a' _ => ?_
      split_ifs with h2 h3
      · rfl
      · subst h2; exact absurd h h3
      · rfl
    · exact (Finset.prod_eq_zero (Finset.mem_univ a) (by rw [if_pos rfl, if_neg h])).symm
  simp only [h1]
  rw [← Fintype.prod_sum (fun a' b' =>
    if a' = a then (if b' = b then T.trans a' b' else 0) else T.trans a' b')]
  rw [Finset.prod_eq_single a]
  · simp
  · intro a' _ ha'
    simp only [if_neg ha', T.sum_one]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The source after local channels `A : X → X'`, `B : Y → Y'`. -/
def channelSource {X' Y' : Type} [Fintype X'] [Fintype Y'] (P : ProbDist (X × Y × Z))
    (A : DMC X X') (B : DMC Y Y') : ProbDist (X' × Y' × Z) where
  pmf w := ∑ x, ∑ y, P.pmf (x, y, w.2.2) * A.trans x w.1 * B.trans y w.2.1
  nonneg w := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (P.nonneg _) (A.nonneg _ _)) (B.nonneg _ _)
  sum_one := by
    calc ∑ w : X' × Y' × Z, ∑ x, ∑ y, P.pmf (x, y, w.2.2) * A.trans x w.1 * B.trans y w.2.1
        = ∑ x, ∑ y, ∑ w : X' × Y' × Z,
            P.pmf (x, y, w.2.2) * A.trans x w.1 * B.trans y w.2.1 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ x, ∑ y, ∑ z, P.pmf (x, y, z) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          simp only [Fintype.sum_prod_type]
          have h1 : ∀ x' : X', ∑ y' : Y', ∑ z, P.pmf (x, y, z) * A.trans x x' * B.trans y y' =
              A.trans x x' * ∑ z, P.pmf (x, y, z) := by
            intro x'
            rw [Finset.sum_comm]
            simp only [← Finset.mul_sum, B.sum_one, mul_one]
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun z _ => mul_comm _ _
          rw [Finset.sum_congr rfl fun x' _ => h1 x', ← Finset.sum_mul, A.sum_one, one_mul]
      _ = 1 := by
          rw [← P.sum_one, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Fintype.sum_prod_type]

/-- **Local channels do not increase the capacity.** -/
theorem secretKeyCapacity_channel_le (h5 : GA_randomize) {X' Y' : Type} [Fintype X'] [Fintype Y']
    (P : ProbDist (X × Y × Z)) (A : DMC X X') (B : DMC Y Y') :
    secretKeyCapacity (channelSource P A B) ≤ secretKeyCapacity P := by
  classical
  refine le_trans ?_ (h5 _ _ _ _ _ P (randFun A) (randFun B))
  have h := secretKeyCapacity_map_le (randomized P (randFun A) (randFun B))
    (fun x => x.2 x.1) (fun y => y.2 y.1) (fun z => z) (fun z => z) fun _ => rfl
  refine le_of_eq_of_le (congrArg secretKeyCapacity ?_) h
  unfold randomized
  rw [map_comp_eq]
  refine Known.Operational.probDist_eq_of_pmf fun ⟨x', y', z⟩ => ?_
  rw [ivsk_map_pmf]
  symm
  rw [Fintype.sum_prod_type]
  trans ∑ w : X × Y × Z, (if w.2.2 = z then P.pmf w else 0) *
    (A.trans w.1 x' * B.trans w.2.1 y')
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [← randFun_marg A, ← randFun_marg B, Finset.sum_mul_sum, Finset.mul_sum,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m2 _ => ?_
    rw [show (P.prod ((randFun A).prod (randFun B))).pmf (w, (m1, m2)) =
      P.pmf w * ((randFun A).pmf m1 * (randFun B).pmf m2) from rfl]
    simp only [Function.comp, Prod.mk.injEq]
    by_cases a1 : m1 w.1 = x' <;> by_cases a2 : m2 w.2.1 = y' <;> by_cases a3 : w.2.2 = z <;>
      simp [a1, a2, a3]
  · show _ = ∑ x, ∑ y, P.pmf (x, y, z) * A.trans x x' * B.trans y y'
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single z]
    · rw [if_pos rfl]; ring
    · intro z' _ hz'; rw [if_neg hz', zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

end LocalChannels

end InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropper
