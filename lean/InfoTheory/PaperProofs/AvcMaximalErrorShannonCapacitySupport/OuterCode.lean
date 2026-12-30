import InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacitySupport.Tail

/-!
# From small lists to unique decoding

`𝒜` is a finite inner code used as an alphabet, `T y` the inner list, and `f a a'` a bounded
antisymmetric statistic with positive mean whenever `a` is sent and `a' ≠ a`, whatever the jammer
does.  An outer code over `𝒜` is decoded in two steps: keep the messages whose letters lie in
almost all inner lists, then let the survivors play a tournament with the statistics `f`.
Antisymmetry makes the winner unique.
-/

open scoped BigOperators
open Classical

namespace InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity

variable {A O S : Type*} [Fintype A] [Fintype O] [Fintype S]

/-- Number of coordinates at which `c` leaves the lists `T`. -/
noncomputable def misses {N : ℕ} (T : Fin N → Finset A) (c : Fin N → A) : ℕ :=
  (Finset.univ.filter fun i => c i ∉ T i).card

/-- Words that leave lists of size at most `l` in at most `d` coordinates. -/
lemma card_misses_le {N l d : ℕ} (T : Fin N → Finset A) (hl : 1 ≤ l) (hA : 1 ≤ Fintype.card A)
    (hT : ∀ i, (T i).card ≤ l) :
    (Finset.univ.filter fun c : Fin N → A => misses T c ≤ d).card ≤
      2 ^ N * l ^ N * Fintype.card A ^ d := by
  let F : Finset (Fin N) → Finset (Fin N → A) := fun U =>
    Fintype.piFinset fun i => if i ∈ U then Finset.univ else T i
  have hsub : (Finset.univ.filter fun c : Fin N → A => misses T c ≤ d) ⊆
      (Finset.univ.filter fun U : Finset (Fin N) => U.card ≤ d).biUnion F := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨Finset.univ.filter fun i => c i ∉ T i, hc, ?_⟩
    simp only [F, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i
    by_cases h : c i ∈ T i <;> simp [h]
  have hF : ∀ U : Finset (Fin N), U.card ≤ d → (F U).card ≤ l ^ N * Fintype.card A ^ d := by
    intro U hU
    simp only [F, Fintype.card_piFinset]
    calc ∏ i, (if i ∈ U then (Finset.univ : Finset A) else T i).card
        ≤ ∏ i, (l * if i ∈ U then Fintype.card A else 1) := by
          refine Finset.prod_le_prod' fun i _ => ?_
          by_cases h : i ∈ U
          · simp only [h, ite_true, Finset.card_univ]; exact Nat.le_mul_of_pos_left _ hl
          · simpa [h] using hT i
      _ = l ^ N * Fintype.card A ^ U.card := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hA hU)
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin N) => U.card ≤ d), (F U).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _U ∈ Finset.univ.filter (fun U : Finset (Fin N) => U.card ≤ d),
          l ^ N * Fintype.card A ^ d :=
        Finset.sum_le_sum fun U hU => hF U (Finset.mem_filter.mp hU).2
    _ ≤ 2 ^ N * (l ^ N * Fintype.card A ^ d) := by
        rw [Finset.sum_const, smul_eq_mul]
        refine Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans ?_)
        simp
    _ = _ := (mul_assoc _ _ _).symm

/-- Greedy packing: many words with pairwise distance larger than `d`. -/
lemma exists_packing {N : ℕ} (d : ℕ) (hA : 1 ≤ Fintype.card A) :
    ∃ Q : Finset (Fin N → A),
      (∀ c ∈ Q, ∀ c' ∈ Q, c ≠ c' → d < (Finset.univ.filter fun i => c' i ≠ c i).card) ∧
      Fintype.card A ^ N ≤ Q.card * (2 ^ N * Fintype.card A ^ d) := by
  let good : Finset (Finset (Fin N → A)) := Finset.univ.filter fun Q =>
    ∀ c ∈ Q, ∀ c' ∈ Q, c ≠ c' → d < (Finset.univ.filter fun i => c' i ≠ c i).card
  have hne : good.Nonempty := ⟨∅, by simp [good]⟩
  obtain ⟨Q, hQ, hmax⟩ := good.exists_max_image Finset.card hne
  have hQ' := (Finset.mem_filter.mp hQ).2
  refine ⟨Q, hQ', ?_⟩
  let ball : (Fin N → A) → Finset (Fin N → A) := fun c =>
    Finset.univ.filter fun c' => misses (fun i => {c i}) c' ≤ d
  have hmiss : ∀ c c' : Fin N → A, misses (fun i => {c i}) c' =
      (Finset.univ.filter fun i => c' i ≠ c i).card := by
    intro c c'; simp [misses]
  have hsymm : ∀ c c' : Fin N → A, (Finset.univ.filter fun i => c' i ≠ c i).card =
      (Finset.univ.filter fun i => c i ≠ c' i).card := by
    intro c c'; simp only [ne_comm]
  have hcover : (Finset.univ : Finset (Fin N → A)) ⊆ Q.biUnion ball := by
    intro x _
    by_contra hx
    have hx' : ∀ c ∈ Q, d < (Finset.univ.filter fun i => x i ≠ c i).card := by
      intro c hc
      by_contra h
      exact hx (Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [hmiss]; omega⟩⟩)
    have hxQ : x ∉ Q := fun h => by simpa using hx' x h
    have hins : insert x Q ∈ good := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro c hc c' hc' hcc
      rcases Finset.mem_insert.mp hc with h1 | h1
      · rcases Finset.mem_insert.mp hc' with h2 | h2
        · exact absurd (h1.trans h2.symm) hcc
        · rw [h1, hsymm]; exact hx' c' h2
      · rcases Finset.mem_insert.mp hc' with h2 | h2
        · rw [h2]; exact hx' c h1
        · exact hQ' c h1 c' h2 hcc
    have := hmax _ hins
    rw [Finset.card_insert_of_notMem hxQ] at this
    omega
  calc Fintype.card A ^ N = (Finset.univ : Finset (Fin N → A)).card := by simp
    _ ≤ _ := Finset.card_le_card hcover
    _ ≤ ∑ c ∈ Q, (ball c).card := Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ Q, 2 ^ N * Fintype.card A ^ d := by
        refine Finset.sum_le_sum fun c _ => ?_
        have := card_misses_le (d := d) (fun i => ({c i} : Finset A)) le_rfl hA (fun i => by simp)
        simpa [ball] using this
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]

/-- One draw per block controls every weight function of a finite family at once. -/
lemma exists_selection {J Θ : Type*} [Fintype Θ] [Nonempty Θ] {L Q : ℕ} (hQ : 0 < Q)
    (e : Fin L × Fin Q → J) (v : Θ → J → ℝ) (h0 : ∀ t c, 0 ≤ v t c) (h1 : ∀ t c, v t c ≤ 1)
    {G : ℝ} (hG : ∀ t, ∑ r, v t (e r) ≤ G) :
    ∃ C : Fin L → Fin Q, ∀ t, ∑ j, v t (e (j, C j)) ≤ Real.log (Fintype.card Θ) + 2 * G / Q := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  haveI : Nonempty (Fin Q) := ⟨⟨0, hQ⟩⟩
  have hcard : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast Fintype.card_pos
  have hone : ∀ t, ∑ C : Fin L → Fin Q, Real.exp (∑ j, v t (e (j, C j))) ≤
      (Q : ℝ) ^ L * Real.exp (2 * G / Q) := by
    intro t
    calc ∑ C : Fin L → Fin Q, Real.exp (∑ j, v t (e (j, C j)))
        = ∏ j, ∑ q, Real.exp (v t (e (j, q))) := by
          rw [Fintype.prod_sum]
          exact Finset.sum_congr rfl fun C _ => Real.exp_sum _ _
      _ ≤ ∏ j : Fin L, (Q * Real.exp (2 / Q * ∑ q, v t (e (j, q)))) := by
          refine Finset.prod_le_prod₀ (fun j _ => Finset.sum_nonneg fun q _ => Real.exp_nonneg _)
            fun j _ => ?_
          calc ∑ q, Real.exp (v t (e (j, q))) ≤ ∑ q, (1 + 2 * v t (e (j, q))) := by
                refine Finset.sum_le_sum fun q _ => ?_
                have hv0 := h0 t (e (j, q)); have hv1 := h1 t (e (j, q))
                have := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
                  (by rw [abs_of_nonneg hv0]; exact hv1 : |v t (e (j, q))| ≤ 1))).2
                nlinarith
            _ = Q * (2 / Q * ∑ q, v t (e (j, q)) + 1) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp; field_simp; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hQ'.le
      _ = (Q : ℝ) ^ L * Real.exp (2 / Q * ∑ r, v t (e r)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← Real.exp_sum, ← Finset.mul_sum, Fintype.sum_prod_type]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          rw [mul_div_right_comm]
          exact mul_le_mul_of_nonneg_left (hG t) (by positivity)
  have hsum : ∑ C : Fin L → Fin Q, ∑ t, Real.exp (∑ j, v t (e (j, C j))) ≤
      ∑ _C : Fin L → Fin Q, Fintype.card Θ * Real.exp (2 * G / Q) := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun t _ => hone t).trans (le_of_eq ?_)
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin]
    push_cast; ring
  obtain ⟨C, _, hC⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  refine ⟨C, fun t => ?_⟩
  have h := (Finset.single_le_sum (f := fun t => Real.exp (∑ j, v t (e (j, C j))))
    (fun _ _ => Real.exp_nonneg _) (Finset.mem_univ t)).trans hC
  have h2 := Real.log_le_log (Real.exp_pos _) h
  rwa [Real.log_exp, Real.log_mul hcard.ne' (Real.exp_ne_zero _), Real.log_exp] at h2

/-- Output law of a block of super-letters. -/
def blockLaw {N : ℕ} (p : S → A → O → ℝ) (s : Fin N → S) (c : Fin N → A) (y : Fin N → O) : ℝ :=
  ∏ i, p (s i) (c i) (y i)

section
variable (p : S → A → O → ℝ) (T : O → Finset A) (f : A → A → O → ℝ)

/-- Keep `c` when its letters miss at most `d` of the inner lists. -/
def Survives {N : ℕ} (d : ℕ) (y : Fin N → O) (c : Fin N → A) : Prop := misses (fun i => T (y i)) c ≤ d

/-- `c` beats `c'` on `y`. -/
def Beats {N : ℕ} (y : Fin N → O) (c c' : Fin N → A) : Prop := 0 < ∑ i, f (c i) (c' i) (y i)

/-- A survivor that beats every other survivor. -/
def Wins {N L : ℕ} (enc : Fin L → Fin N → A) (d : ℕ) (y : Fin N → O) (j : Fin L) : Prop :=
  Survives T d y (enc j) ∧ ∀ j', j' ≠ j → Survives T d y (enc j') → Beats f y (enc j) (enc j')

lemma wins_unique (hanti : ∀ a a' y, f a a' y = -f a' a y) {N L : ℕ} {enc : Fin L → Fin N → A}
    {d : ℕ} {y : Fin N → O} {j j' : Fin L} (h : Wins T f enc d y j) (h' : Wins T f enc d y j') :
    j = j' := by
  by_contra hne
  have h1 := h.2 j' (Ne.symm hne) h'.1
  have h2 := h'.2 j hne h.1
  unfold Beats at h1 h2
  have : ∑ i, f (enc j' i) (enc j i) (y i) = -∑ i, f (enc j i) (enc j' i) (y i) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => hanti _ _ _
  linarith

/-- Finite-length bound for the outer code. -/
theorem outer_code [Nonempty A] [Nonempty S]
    (hp0 : ∀ s a y, 0 ≤ p s a y) (hp1 : ∀ s a, ∑ y, p s a y = 1)
    {l : ℕ} (hl : 1 ≤ l) (hT : ∀ y, (T y).card ≤ l)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (homit : ∀ s a, ∑ y, (if a ∉ T y then p s a y else 0) ≤ δ)
    (hf1 : ∀ a a' y, |f a a' y| ≤ 1) (hanti : ∀ a a' y, f a a' y = -f a' a y)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hsep : ∀ s a a', a ≠ a' → η ≤ ∑ y, p s a y * f a a' y)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) {N L : ℕ} (hN : 0 < N) (hL : 0 < L)
    (hsize : L * (N ^ 2 * (2 ^ N * l ^ N * Fintype.card A ^ ⌊2 * δ * N⌋₊)) *
      (2 ^ N * Fintype.card A ^ ⌊β * N⌋₊) ≤ Fintype.card A ^ N) :
    ∃ (enc : Fin L → Fin N → A) (dec : (Fin N → O) → Fin L), ∀ j (s : Fin N → S),
      ∑ y, (if dec y ≠ j then blockLaw p s (enc j) y else 0) ≤
        Real.exp (-(δ ^ 2 * N / 16)) +
          (N * Real.log (Fintype.card A * Fintype.card S) + 2) *
            (1 / (N : ℝ) ^ 2 + Real.exp (-((η * β) ^ 2 * N / 16))) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hA : 1 ≤ Fintype.card A := Fintype.card_pos
  set d := ⌊2 * δ * N⌋₊ with hd
  set G := 2 ^ N * l ^ N * Fintype.card A ^ d with hG
  have hGpos : 0 < G := by positivity
  set V := 2 ^ N * Fintype.card A ^ ⌊β * N⌋₊ with hV
  have hVpos : 0 < V := by positivity
  obtain ⟨Q, hQdist, hQcard⟩ := exists_packing (A := A) (N := N) ⌊β * N⌋₊ hA
  have hLQ : L * (N ^ 2 * G) ≤ Q.card := Nat.le_of_mul_le_mul_right (hsize.trans hQcard) hVpos
  have hq : 0 < N ^ 2 * G := by positivity
  -- an injective labelling of `L` blocks
  obtain ⟨e, heinj⟩ : ∃ e : Fin L × Fin (N ^ 2 * G) → Q, Function.Injective e := by
    have : Fintype.card (Fin L × Fin (N ^ 2 * G)) ≤ Fintype.card Q := by simpa using hLQ
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le this
    exact ⟨e, e.injective⟩
  have hb0 : ∀ (s : Fin N → S) c y, 0 ≤ blockLaw p s c y := fun s c y =>
    Finset.prod_nonneg fun i _ => hp0 _ _ _
  have hb1 : ∀ (s : Fin N → S) c, ∑ y, blockLaw p s c y = 1 := by
    intro s c
    unfold blockLaw
    rw [← Fintype.prod_sum]
    simp [hp1]
  set u : (Fin N → A) → (Fin N → S) → (Fin N → A) → ℝ := fun c s c' =>
    ∑ y, if Survives T d y c' then blockLaw p s c y else 0 with hu
  have hu0 : ∀ c s c', 0 ≤ u c s c' := fun c s c' =>
    Finset.sum_nonneg fun y _ => by split_ifs <;> first | exact hb0 _ _ _ | exact le_rfl
  have husum : ∀ c s, ∑ c', u c s c' ≤ G := by
    intro c s
    calc ∑ c', u c s c' = ∑ y, blockLaw p s c y *
          ((Finset.univ.filter fun c' => Survives T d y c').card : ℝ) := by
          simp only [hu]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ y, blockLaw p s c y * (G : ℝ) := by
          refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (hb0 _ _ _)
          have h : (Finset.univ.filter fun c' => misses (fun i => T (y i)) c' ≤ d).card ≤ G :=
            card_misses_le (d := d) (fun i => T (y i)) hl hA fun i => hT (y i)
          have h2 : (Finset.univ.filter fun c' => Survives T d y c').card ≤ G := by
            refine (Finset.card_le_card fun c' hc' => ?_).trans h
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc').2⟩
          exact_mod_cast h2
      _ = G := by rw [← Finset.sum_mul, hb1, one_mul]
  -- normalised weights
  let v : (Fin N → A) × (Fin N → S) → Q → ℝ := fun t c' => min ((N : ℝ) ^ 2 * u t.1 t.2 c') 1
  have hv0 : ∀ t c, 0 ≤ v t c := fun t c =>
    le_min (mul_nonneg (by positivity) (hu0 _ _ _)) zero_le_one
  obtain ⟨C, hC⟩ := exists_selection hq e v hv0 (fun t c => min_le_right _ _)
    (G := (N : ℝ) ^ 2 * G) (fun t => by
      calc ∑ r, v t (e r) ≤ ∑ c' : Q, v t c' := by
            rw [← Finset.sum_image (s := Finset.univ) (g := e) (f := fun c' => v t c')
              (fun _ _ _ _ h => heinj h)]
            exact Finset.sum_le_univ_sum_of_nonneg fun c => hv0 t c
        _ ≤ ∑ c' : Q, (N : ℝ) ^ 2 * u t.1 t.2 c' := Finset.sum_le_sum fun c _ => min_le_left _ _
        _ = (N : ℝ) ^ 2 * ∑ c' ∈ Q, u t.1 t.2 c' := by
            rw [← Finset.mul_sum, Finset.sum_coe_sort Q (fun c' => u t.1 t.2 c')]
        _ ≤ (N : ℝ) ^ 2 * ∑ c', u t.1 t.2 c' := by
            exact mul_le_mul_of_nonneg_left
              (Finset.sum_le_univ_sum_of_nonneg fun c => hu0 _ _ _) (by positivity)
        _ ≤ _ := by gcongr; exact husum _ _)
  set enc : Fin L → Fin N → A := fun j => (e (j, C j) : Fin N → A) with henc
  have henc_ne : ∀ j j', j' ≠ j → enc j ≠ enc j' := by
    intro j j' hne h
    have := heinj (Subtype.ext h)
    exact hne (congrArg Prod.fst this).symm
  let dec : (Fin N → O) → Fin L := fun y =>
    if h : ∃ j, Wins T f enc d y j then h.choose else ⟨0, hL⟩
  have hdec : ∀ y j, Wins T f enc d y j → dec y = j := by
    intro y j hj
    have h : ∃ j, Wins T f enc d y j := ⟨j, hj⟩
    simp only [dec, dif_pos h]
    exact wins_unique T f hanti h.choose_spec hj
  refine ⟨enc, dec, fun j s => ?_⟩
  -- the sent word survives
  have hsurv : ∑ y, (if ¬ Survives T d y (enc j) then blockLaw p s (enc j) y else 0) ≤
      Real.exp (-(δ ^ 2 * N / 16)) := by
    have htail := prod_tail (ι := Fin N) (fun i y => p (s i) (enc j i) y)
      (fun i y => if enc j i ∈ T y then 1 else 0) (fun i b => hp0 _ _ _) (fun i => hp1 _ _)
      (c := 1) (τ := δ) (A := (1 - δ) * N) one_pos
      (fun i b => by split_ifs <;> norm_num) hδ0 (by linarith) (by
        calc (1 - δ) * N = ∑ _i : Fin N, (1 - δ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
          _ ≤ _ := Finset.sum_le_sum fun i _ => by
            have h1 := homit (s i) (enc j i)
            have h2 : ∑ b, p (s i) (enc j i) b * (if enc j i ∈ T b then (1 : ℝ) else 0) +
                ∑ y, (if enc j i ∉ T y then p (s i) (enc j i) y else 0) = 1 := by
              rw [← Finset.sum_add_distrib]
              refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) (hp1 (s i) (enc j i))
              by_cases h : enc j i ∈ T b <;> simp [h]
            linarith)
    refine (Finset.sum_le_sum fun y _ => ?_).trans (htail.trans (le_of_eq (by simp)))
    by_cases hs : Survives T d y (enc j)
    · simp only [hs, not_true, ite_false]
      split_ifs <;> first | exact Finset.prod_nonneg fun i _ => hp0 _ _ _ | exact le_rfl
    · rw [if_pos hs, if_pos]
      · rfl
      · have hm : d < misses (fun i => T (y i)) (enc j) := not_le.mp hs
        have hm' : 2 * δ * N < misses (fun i => T (y i)) (enc j) := Nat.lt_of_floor_lt hm
        have hsum : (∑ i, if enc j i ∈ T (y i) then (1 : ℝ) else 0) +
            (misses (fun i => T (y i)) (enc j) : ℝ) = N := by
          unfold misses
          rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_add_distrib]
          calc _ = ∑ _i : Fin N, (1 : ℝ) := Finset.sum_congr rfl fun i _ => by
                by_cases h : enc j i ∈ T (y i) <;> simp [h]
            _ = N := by simp
        simp only [Fintype.card_fin]
        nlinarith
  -- losing to a fixed other word
  have hlose : ∀ j', j' ≠ j → ∑ y, (if Survives T d y (enc j') ∧ ¬ Beats f y (enc j) (enc j') then
      blockLaw p s (enc j) y else 0) ≤
      v (enc j, s) (e (j', C j')) * (1 / (N : ℝ) ^ 2 + Real.exp (-((η * β) ^ 2 * N / 16))) := by
    intro j' hne
    have hdist := hQdist _ (e (j, C j)).2 _ (e (j', C j')).2 (henc_ne j j' hne)
    have hdist' : β * N < ((Finset.univ.filter fun i => enc j' i ≠ enc j i).card : ℝ) :=
      Nat.lt_of_floor_lt hdist
    have hle_u : ∑ y, (if Survives T d y (enc j') ∧ ¬ Beats f y (enc j) (enc j') then
        blockLaw p s (enc j) y else 0) ≤ u (enc j) s (enc j') := by
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases h : Survives T d y (enc j') <;> by_cases h' : Beats f y (enc j) (enc j') <;>
        simp [h, h', hb0]
    have hle_t : ∑ y, (if Survives T d y (enc j') ∧ ¬ Beats f y (enc j) (enc j') then
        blockLaw p s (enc j) y else 0) ≤ Real.exp (-((η * β) ^ 2 * N / 16)) := by
      have htail := prod_tail (ι := Fin N) (fun i y => p (s i) (enc j i) y)
        (fun i y => f (enc j i) (enc j' i) y) (fun i b => hp0 _ _ _) (fun i => hp1 _ _)
        (c := 1) (τ := η * β) (A := η * β * N) one_pos (fun i b => hf1 _ _ _) (by positivity)
        (by nlinarith) (by
          calc η * β * N = η * (β * N) := by ring
            _ ≤ η * ((Finset.univ.filter fun i => enc j' i ≠ enc j i).card : ℝ) := by gcongr
            _ = ∑ i, (if enc j' i ≠ enc j i then η else 0) := by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
            _ ≤ _ := Finset.sum_le_sum fun i _ => by
                by_cases h : enc j' i = enc j i
                · rw [if_neg (by simpa using h)]
                  have hz : ∀ b, f (enc j i) (enc j' i) b = 0 := fun b => by
                    have := hanti (enc j i) (enc j i) b
                    rw [h]; linarith
                  simp [hz]
                · rw [if_pos h]; exact hsep _ _ _ (Ne.symm h))
      refine (Finset.sum_le_sum fun y _ => ?_).trans (htail.trans (le_of_eq (by simp)))
      by_cases h' : Beats f y (enc j) (enc j')
      · simp only [h', not_true, and_false, ite_false]
        split_ifs <;> first | exact Finset.prod_nonneg fun i _ => hp0 _ _ _ | exact le_rfl
      · have h'' : ∑ i, f (enc j i) (enc j' i) (y i) ≤ η * β * N - η * β * Fintype.card (Fin N) := by
          simpa [Beats] using h'
        rw [if_pos h'']
        split_ifs <;> first | exact le_rfl | exact hb0 _ _ _
    rcases le_total ((N : ℝ) ^ 2 * u (enc j) s (enc j')) 1 with h | h
    · have hv : v (enc j, s) (e (j', C j')) = (N : ℝ) ^ 2 * u (enc j) s (enc j') := min_eq_left h
      rw [hv, mul_add]
      refine hle_u.trans ?_
      have : (N : ℝ) ^ 2 * u (enc j) s (enc j') * (1 / (N : ℝ) ^ 2) = u (enc j) s (enc j') := by
        field_simp
      rw [this]
      exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by positivity) (hu0 _ _ _))
        (Real.exp_nonneg _))
    · have hv : v (enc j, s) (e (j', C j')) = 1 := min_eq_right h
      rw [hv, one_mul]
      exact hle_t.trans (le_add_of_nonneg_left (by positivity))
  have hlosesum : ∑ y, ∑ j' ∈ Finset.univ.erase j,
      (if Survives T d y (enc j') ∧ ¬ Beats f y (enc j) (enc j') then
        blockLaw p s (enc j) y else 0) ≤
      (N * Real.log (Fintype.card A * Fintype.card S) + 2) *
            (1 / (N : ℝ) ^ 2 + Real.exp (-((η * β) ^ 2 * N / 16))) := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑ j' ∈ Finset.univ.erase j, v (enc j, s) (e (j', C j')) *
          (1 / (N : ℝ) ^ 2 + Real.exp (-((η * β) ^ 2 * N / 16))) :=
          Finset.sum_le_sum fun j' hj' => hlose j' (Finset.ne_of_mem_erase hj')
      _ ≤ (∑ j', v (enc j, s) (e (j', C j'))) *
          (1 / (N : ℝ) ^ 2 + Real.exp (-((η * β) ^ 2 * N / 16))) := by
          rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun _ _ _ => hv0 _ _
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ((hC (enc j, s)).trans (le_of_eq ?_)) (by positivity)
          have hG' : (0 : ℝ) < G := by exact_mod_cast hGpos
          have hcA : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
          have hcS : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
          have h2 : 2 * ((N : ℝ) ^ 2 * G) / ((N ^ 2 * G : ℕ) : ℝ) = 2 := by
            push_cast; field_simp
          rw [h2, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin]
          push_cast
          rw [← mul_pow, Real.log_pow]
  calc ∑ y, (if dec y ≠ j then blockLaw p s (enc j) y else 0)
      ≤ ∑ y, ((if ¬ Survives T d y (enc j) then blockLaw p s (enc j) y else 0) +
          ∑ j' ∈ Finset.univ.erase j,
            (if Survives T d y (enc j') ∧ ¬ Beats f y (enc j) (enc j') then
              blockLaw p s (enc j) y else 0)) := by
        refine Finset.sum_le_sum fun y _ => ?_
        have hnn : ∀ j' ∈ Finset.univ.erase j, (0 : ℝ) ≤
            (if Survives T d y (enc j') ∧ ¬ Beats f y (enc j) (enc j') then
              blockLaw p s (enc j) y else 0) := fun j' _ => by
          split_ifs <;> first | exact hb0 _ _ _ | exact le_rfl
        by_cases hdj : dec y = j
        · rw [if_neg (by simpa using hdj)]
          refine add_nonneg ?_ (Finset.sum_nonneg hnn)
          split_ifs <;> first | exact hb0 _ _ _ | exact le_rfl
        · rw [if_pos hdj]
          have hnw : ¬ Wins T f enc d y j := fun h => hdj (hdec y j h)
          by_cases hs : Survives T d y (enc j)
          · have : ∃ j', j' ≠ j ∧ Survives T d y (enc j') ∧ ¬ Beats f y (enc j) (enc j') := by
              by_contra hcon
              push Not at hcon
              exact hnw ⟨hs, hcon⟩
            obtain ⟨j', hne, h1, h2⟩ := this
            have := Finset.single_le_sum hnn (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j'⟩)
            rw [if_pos ⟨h1, h2⟩] at this
            simpa [hs] using this
          · rw [if_pos hs]
            exact le_add_of_nonneg_right (Finset.sum_nonneg hnn)
    _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add hsurv hlosesum

end

end InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity
