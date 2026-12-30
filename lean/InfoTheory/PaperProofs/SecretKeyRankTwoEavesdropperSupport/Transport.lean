import InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropperSupport.RankTwoCert

/-!
# Codes, boundedness of the rate set, Lemma 1 (inequality) and local processing

* `SKCode P n ε R`: a blocklength-`n` protocol of Core's `secretKeyCapacity` meeting the paper's
  criteria (1) at rate `R` and tolerance `ε`; `secretKeyCapacity_eq` unfolds the capacity.
* `rateSet_bddAbove`: the rate set is bounded (by `2 log₂ |Z ⊕ X| + 7/2`), so the supremum in Core's
  definition is a genuine supremum.
* `secretKeyCapacity_le_of_lessNoisy`: **Lemma 1, first statement**, `S(X;Y‖Z) ≤ S(X;Y‖J)`.
* `secretKeyCapacity_map_le`: local deterministic processing by Alice and Bob, together with an
  invertible relabelling of Eve's variable, does not increase the capacity.
-/

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropper

open InfoTheory InfoTheory.Bridge InfoTheory.Solutions.IntrinsicVsSecretKeyGap

section Codes

variable {X Y Z J : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]

/-- A blocklength-`n` protocol meeting the criteria (1) with tolerance `ε` at rate `R`. -/
def SKCode (P : ProbDist (X × Y × Z)) (n : ℕ) (ε R : ℝ) : Prop :=
  ∃ (r kK kM kRA kRB : ℕ) (Pa : ProbDist (Fin kRA)) (Pb : ProbDist (Fin kRB))
    (aliceMsg : (t : ℕ) → (Fin n → X) → Fin kRA → (Fin t → Fin kM) → Fin kM)
    (bobMsg : (t : ℕ) → (Fin n → Y) → Fin kRB → (Fin t → Fin kM) → Fin kM)
    (keyA : (Fin n → X) → Fin kRA → (Fin r → Fin kM) → Fin kK)
    (keyB : (Fin n → Y) → Fin kRB → (Fin r → Fin kM) → Fin kK),
    0 < kK ∧ 0 < kM ∧ 0 < kRA ∧ 0 < kRB ∧
    (log2 (kK : ℝ) / (n : ℝ)) ≥ R - ε ∧
    (∑ w, if skrKAW aliceMsg bobMsg keyA w ≠ skrKBW aliceMsg bobMsg keyB w then
      (skrFull P n kRA kRB Pa Pb).pmf w else 0) ≤ ε ∧
    log2 (kK : ℝ) - condEntropy ((skrFull P n kRA kRB Pa Pb).map (fun w =>
      (skrKAW aliceMsg bobMsg keyA w, (fun i => (w.1 i).2.2, skrTrW aliceMsg bobMsg r w)))) ≤
        (n : ℝ) * ε

/-- The set of achievable rates. -/
def rateSet (P : ProbDist (X × Y × Z)) : Set ℝ :=
  {R : ℝ | 0 ≤ R ∧ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, SKCode P n ε R}

/-- Core's capacity is the supremum of the achievable rates. -/
theorem secretKeyCapacity_eq (P : ProbDist (X × Y × Z)) :
    secretKeyCapacity P = sSup (rateSet P) := rfl

lemma secretKeyCapacity_nonneg' (P : ProbDist (X × Y × Z)) : 0 ≤ secretKeyCapacity P :=
  Real.sSup_nonneg fun _ hR => hR.1

lemma nonempty_of_pd {α : Type*} [Fintype α] (P : ProbDist α) : Nonempty α := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := P.sum_one
  simp at this

lemma snd_map' {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (Q : ProbDist α)
    (f : α → β × γ) : (Q.map f).snd = Q.map (fun a => (f a).2) := by
  classical
  refine Known.Operational.probDist_eq_of_pmf fun c => ?_
  show ∑ b, (Q.map f).pmf (b, c) = _
  simp only [ivsk_map_pmf]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (f a).1]
  · by_cases h : (f a).2 = c
    · rw [if_pos (show f a = ((f a).1, c) by rw [← h]), if_pos h]
    · rw [if_neg (fun hh => h (by rw [hh])), if_neg h]
  · intro b _ hb
    exact if_neg fun hh => hb (by rw [hh])
  · intro h; exact absurd (Finset.mem_univ _) h

lemma fst_map' {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (Q : ProbDist α)
    (f : α → β × γ) : (Q.map f).fst = Q.map (fun a => (f a).1) := by
  classical
  refine Known.Operational.probDist_eq_of_pmf fun c => ?_
  show ∑ b, (Q.map f).pmf (c, b) = _
  simp only [ivsk_map_pmf]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (f a).2]
  · by_cases h : (f a).1 = c
    · rw [if_pos (show f a = (c, (f a).2) by rw [← h]), if_pos h]
    · rw [if_neg (fun hh => h (by rw [hh])), if_neg h]
  · intro b _ hb
    exact if_neg fun hh => hb (by rw [hh])
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Revealing `A` costs at most `log₂ |A|`: `H(K | T) ≤ H(K | A, T) + log₂ |A|`. -/
lemma condEntropy_reveal {Ω K A T : Type*} [Fintype Ω] [Fintype K] [Fintype A] [Fintype T]
    [Nonempty A] (Q : ProbDist Ω) (κ : Ω → K) (α : Ω → A) (τ : Ω → T) :
    condEntropy (Q.map fun w => (κ w, τ w)) ≤
      condEntropy (Q.map fun w => (κ w, (α w, τ w))) + log2 (Fintype.card A : ℝ) := by
  have h1 : shannonEntropy (Q.map fun w => (κ w, τ w)) ≤
      shannonEntropy (Q.map fun w => (κ w, (α w, τ w))) := by
    have := shannonEntropy_map_le (fun p : K × A × T => (p.1, p.2.2))
      (Q.map fun w => (κ w, (α w, τ w)))
    rwa [map_comp_eq] at this
  have h2 := Known.shannonEntropy_le_add (Q.map fun w => (α w, τ w))
  rw [snd_map', fst_map'] at h2
  have h3 := shannonEntropy_le_log2_card (Q.map α)
  unfold condEntropy
  rw [snd_map', snd_map']
  dsimp only
  have e : (fun a => α a) = α := rfl
  simp only [e] at h2
  linarith

end Codes

/-! ## Boundedness of the rate set -/

section Bdd

variable {X Y Z J : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]

/-- The world law marginalizes to `μ` for every channel pattern. -/
lemma ivskWorld_map_fst {Ω S O A : Type*} [Fintype Ω] [Fintype S] [Fintype O] [Fintype A] {n : ℕ}
    (μ : ProbDist Ω) (src : Ω → Fin n → S) (W : Bool → DMC S O) (c : Fin n → Bool) (g : Ω → A) :
    (ivskWorld μ src W c).map (fun p => g p.1) = μ.map g := by
  classical
  refine Known.Operational.probDist_eq_of_pmf fun a => ?_
  rw [ivsk_map_pmf, ivsk_map_pmf]
  exact ivskWorld_sum_ite μ src W c (fun ω => g ω = a)

/-- `H(K | O_cⁿ, T) ≤ H(K | O_c'ⁿ, T) + n log₂ |O|`. -/
lemma ivskHC_le_add {Ω S O K F : Type*} [Fintype Ω] [Fintype S] [Fintype O] [Fintype K]
    [Fintype F] [Nonempty O] {n : ℕ} (μ : ProbDist Ω) (src : Ω → Fin n → S)
    (W : Bool → DMC S O) (κ : Ω → K) (φ : Ω → F) (c c' : Fin n → Bool) :
    ivskHC μ src W κ φ c ≤ ivskHC μ src W κ φ c' + n * log2 (Fintype.card O : ℝ) := by
  classical
  have h1 : ivskHC μ src W κ φ c ≤ condEntropy (μ.map fun ω => (κ ω, φ ω)) := by
    have := condEntropy_le_map_right ((ivskWorld μ src W c).map (fun p => (κ p.1, (p.2, φ p.1))))
      (fun q => q.2)
    rw [map_comp_eq] at this
    have e : (ivskWorld μ src W c).map ((Prod.map id fun q : (Fin n → O) × F => q.2) ∘
        fun p => (κ p.1, (p.2, φ p.1))) = μ.map fun ω => (κ ω, φ ω) :=
      ivskWorld_map_fst μ src W c (fun ω => (κ ω, φ ω))
    rwa [e] at this
  have h2 := condEntropy_reveal (ivskWorld μ src W c') (fun p => κ p.1) (fun p => p.2)
    (fun p => φ p.1)
  have e2 : (ivskWorld μ src W c').map (fun p => (κ p.1, φ p.1)) = μ.map fun ω => (κ ω, φ ω) :=
    ivskWorld_map_fst μ src W c' (fun ω => (κ ω, φ ω))
  rw [e2] at h2
  have h3 : log2 (Fintype.card (Fin n → O) : ℝ) = n * log2 (Fintype.card O : ℝ) := by
    unfold log2
    rw [Fintype.card_fun, Fintype.card_fin]; push_cast; rw [Real.log_pow]; ring
  rw [h3] at h2
  exact h1.trans h2

/-- Alice's symbol, revealed: `V(j | x, y) = 𝟙[j = x]`. -/
noncomputable def revealX (X Y : Type*) [Fintype X] [Fintype Y] : DMC (X × Y) X := by
  classical
  exact
    { trans := fun s j => if j = s.1 then 1 else 0
      nonneg := fun s j => by split_ifs <;> norm_num
      sum_one := fun s => by simp }

/-- **The rate set is bounded above.** -/
theorem rateSet_bddAbove (P : ProbDist (X × Y × Z)) : BddAbove (rateSet P) := by
  classical
  obtain ⟨x0, y0, z0⟩ := (nonempty_of_pd P).some
  have : Nonempty (Z ⊕ X) := ⟨Sum.inl z0⟩
  set B := log2 (Fintype.card (Z ⊕ X) : ℝ) with hB
  have hB0 : 0 ≤ B := by
    have : (1 : ℝ) ≤ Fintype.card (Z ⊕ X) := by exact_mod_cast Fintype.card_pos
    exact div_nonneg (Real.log_nonneg this) (Real.log_pos one_lt_two).le
  refine ⟨2 * B + 7 / 2, fun R hR => ?_⟩
  obtain ⟨N, hN⟩ := hR.2 (1 / 2) (by norm_num)
  obtain ⟨n, hnN, hn1'⟩ : ∃ n, N ≤ n ∧ 1 ≤ n := ⟨max N 1, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨r, kK, kM, kRA, kRB, Pa, Pb, aliceMsg, bobMsg, keyA, keyB, hkK, -, -, -, hrate, herr,
    hsec⟩ := hN n hnN
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1'
  have hW := isEveChannel_eveVersion P
  set W := eveVersion P
  rw [skr_transport_sec P W Pa Pb aliceMsg bobMsg keyA hW,
    ivskHC_embed _ _ W (revealX X Y)] at hsec
  have hle := ivskHC_le_add (skrMu (pxyDist P) Pa Pb) (fun ω => ω.1) (embW W (revealX X Y))
    (skrKA aliceMsg bobMsg keyA) (skrTr aliceMsg bobMsg r) (fun _ => true) (fun _ => false)
  rw [skr_CI (pxyDist P) Pa Pb aliceMsg bobMsg keyA keyB (embW W (revealX X Y))
    (fun x => Sum.elim (fun _ => 0) (fun j => if j = x then 1 else 0))
    (fun y => Sum.elim (fun _ => 0) (fun j => pxy P (j, y)))
    (by intro x o; cases o <;> simp; split_ifs <;> norm_num)
    (by intro y o; cases o <;> simp [pxy_nonneg])
    (by
      intro x y o
      cases o with
      | inl z => simp [embW, dmcInr]
      | inr j =>
        by_cases h : j = x
        · subst h; simp [embW, dmcInr, revealX, pxyDist]
        · simp [embW, dmcInr, revealX, h])] at hle
  have hf := skr_fano (pxyDist P) Pa Pb aliceMsg bobMsg keyA keyB (embW W (revealX X Y)) hkK
  rw [← skr_transport_err P W Pa Pb aliceMsg bobMsg keyA keyB hW] at hf
  have hlog : 0 ≤ log2 (kK : ℝ) := by
    have : (1 : ℝ) ≤ kK := by exact_mod_cast hkK
    exact div_nonneg (Real.log_nonneg this) (Real.log_pos one_lt_two).le
  have hpe := mul_le_mul_of_nonneg_right herr hlog
  have hmain : log2 (kK : ℝ) ≤ n * (2 * B + 3) := by
    have hnB : (1 : ℝ) ≤ n * 1 := by linarith
    nlinarith
  have : log2 (kK : ℝ) / n ≤ 2 * B + 3 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  linarith

/-- A code-by-code inclusion gives an inequality of capacities. -/
lemma secretKeyCapacity_le_of_code {X' Y' Z' : Type*} [Fintype X'] [Fintype Y'] [Fintype Z']
    {P : ProbDist (X × Y × Z)} {P' : ProbDist (X' × Y' × Z')}
    (h : ∀ n ε R, SKCode P n ε R → SKCode P' n ε R) :
    secretKeyCapacity P ≤ secretKeyCapacity P' := by
  refine Real.sSup_le (fun R hR => ?_) (secretKeyCapacity_nonneg' P')
  refine le_csSup (rateSet_bddAbove P') ⟨hR.1, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hR.2 ε hε
  exact ⟨N, fun n hn => h _ _ _ (hN n hn)⟩

end Bdd

/-! ## Lemma 1, first statement -/

section LemmaOne

variable {X Y Z J : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]

/-- The source `(X, Y, J)` with law `P_XY V`. -/
def certSource (P : ProbDist (X × Y × Z)) (V : DMC (X × Y) J) : ProbDist (X × Y × J) where
  pmf w := pxy P (w.1, w.2.1) * V.trans (w.1, w.2.1) w.2.2
  nonneg w := mul_nonneg (pxy_nonneg P _) (V.nonneg _ _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, V.sum_one, mul_one]
    rw [← Fintype.sum_prod_type']; exact pxy_sum P

lemma pxy_certSource (P : ProbDist (X × Y × Z)) (V : DMC (X × Y) J) (s : X × Y) :
    pxy (certSource P V) s = pxy P s := by
  show ∑ j, pxy P s * V.trans s j = _
  rw [← Finset.mul_sum, V.sum_one, mul_one]

lemma pxyDist_certSource (P : ProbDist (X × Y × Z)) (V : DMC (X × Y) J) :
    pxyDist (certSource P V) = pxyDist P :=
  Known.Operational.probDist_eq_of_pmf fun s => pxy_certSource P V s

lemma isEveChannel_certSource (P : ProbDist (X × Y × Z)) (V : DMC (X × Y) J) :
    IsEveChannel (certSource P V) V := by
  intro x y j
  rw [pxy_certSource]; rfl

/-- The all-`V` world is unchanged by embedding into `Z ⊕ J`. -/
lemma ivskHC_embed_right {S Ω K F : Type*} [Fintype S] [Fintype Ω] [Fintype K] [Fintype F]
    {n : ℕ} (μ : ProbDist Ω) (src : Ω → Fin n → S) (W : DMC S Z) (V : DMC S J) (κ : Ω → K)
    (φ : Ω → F) :
    ivskHC μ src (fun _ => V) κ φ (fun _ => true) =
      ivskHC μ src (embW W V) κ φ (fun _ => false) := by
  classical
  rw [ivskHC_eq, ivskHC_eq]
  refine Fintype.sum_of_injective (fun o i => (Sum.inr (o i) : Z ⊕ J)) ?_ _ _ ?_ ?_
  · intro o o' h
    funext i
    exact Sum.inr_injective (congrFun h i)
  · intro o ho
    have hex : ∃ i, ∀ z, o i ≠ Sum.inr z := by
      by_contra hcon
      push Not at hcon
      choose g hg using hcon
      exact ho ⟨g, funext fun i => (hg i).symm⟩
    obtain ⟨i, hi⟩ := hex
    obtain ⟨j, hj⟩ : ∃ j, o i = Sum.inl j := by
      cases h : o i with
      | inr z => exact absurd h (hi z)
      | inl j => exact ⟨j, rfl⟩
    refine Finset.sum_eq_zero fun f _ => ?_
    rw [colEnt_congr (w := fun _ => (0 : ℝ)) (fun k => ?_), colEnt_zero]
    unfold ivskCol
    refine Finset.sum_eq_zero fun ω _ => ?_
    split_ifs
    · rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [embW, dmcInr, hj]), mul_zero]
    · rfl
  · intro o
    rfl

/-- **Lemma 1, first statement.** If Eve's channel is less noisy than `V` on `Ω`, then
    `S(X; Y ‖ Z) ≤ S(X; Y ‖ J)`, where `J` is produced from `(X, Y)` by `V`. -/
theorem secretKeyCapacity_le_of_lessNoisy (P : ProbDist (X × Y × Z)) (W : DMC (X × Y) Z)
    (V : DMC (X × Y) J) (hW : IsEveChannel P W) (hLN : LessNoisyOn (fun s => 0 < pxy P s) W V) :
    secretKeyCapacity P ≤ secretKeyCapacity (certSource P V) := by
  refine secretKeyCapacity_le_of_code fun n ε R hc => ?_
  obtain ⟨r, kK, kM, kRA, kRB, Pa, Pb, aliceMsg, bobMsg, keyA, keyB, hkK, h1, h2, h3, hrate, herr,
    hsec⟩ := hc
  have hV := isEveChannel_certSource P V
  refine ⟨r, kK, kM, kRA, kRB, Pa, Pb, aliceMsg, bobMsg, keyA, keyB, hkK, h1, h2, h3, hrate, ?_, ?_⟩
  · rw [skr_transport_err (certSource P V) V Pa Pb aliceMsg bobMsg keyA keyB hV,
      pxyDist_certSource, ← skr_transport_err P W Pa Pb aliceMsg bobMsg keyA keyB hW]
    exact herr
  · rw [skr_transport_sec (certSource P V) V Pa Pb aliceMsg bobMsg keyA hV, pxyDist_certSource,
      ivskHC_embed_right _ _ W V]
    rw [skr_transport_sec P W Pa Pb aliceMsg bobMsg keyA hW, ivskHC_embed _ _ W V] at hsec
    have hsupp : ∀ (ω : (Fin n → X × Y) × Fin kRA × Fin kRB) i,
        ¬ 0 < pxy P (ω.1 i) → (skrMu (pxyDist P) Pa Pb).pmf ω = 0 := by
      intro ω i hi
      have h0 : pxy P (ω.1 i) = 0 := le_antisymm (not_lt.mp hi) (pxy_nonneg P _)
      show (∏ j, pxy P (ω.1 j)) * (Pa.pmf ω.2.1 * Pb.pmf ω.2.2) = 0
      rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, zero_mul]
    have hH := skrHC_mono (skrMu (pxyDist P) Pa Pb) (fun ω => ω.1) (embW W V)
      (skrKA aliceMsg bobMsg keyA) (skrTr aliceMsg bobMsg r) (fun s => 0 < pxy P s) hsupp
      (fun Q hQ hQΩ => by
        show ∑ a, colEnt (fun k => ∑ s, Q k s * (dmcInl (J := J) W).trans s a) ≤
          ∑ a, colEnt (fun k => ∑ s, Q k s * (dmcInr (Z := Z) V).trans s a)
        rw [colsum_inl, colsum_inr]
        exact lessNoisyOn_column hLN (Fin kK) Q hQ hQΩ)
    linarith

end LemmaOne

/-! ## Local processing -/

section Local

variable {X Y Z X' Y' Z' : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype X'] [Fintype Y']
  [Fintype Z']

lemma map_sum_ite {α β : Type*} [Fintype α] [Fintype β] (Q : ProbDist α) (f : α → β)
    (p : β → Prop) [DecidablePred p] :
    (∑ b, if p b then (Q.map f).pmf b else 0) = ∑ a, if p (f a) then Q.pmf a else 0 := by
  classical
  simp only [ivsk_map_pmf]
  have : ∀ b, (if p b then ∑ a, (if f a = b then Q.pmf a else 0) else 0) =
      ∑ a, if f a = b then (if p (f a) then Q.pmf a else 0) else 0 := by
    intro b
    split_ifs with h
    · refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hb : f a = b
      · rw [if_pos hb, if_pos hb, if_pos (by rw [hb]; exact h)]
      · rw [if_neg hb, if_neg hb]
    · refine (Finset.sum_eq_zero fun a _ => ?_).symm
      by_cases hb : f a = b
      · rw [if_pos hb, if_neg (by rw [hb]; exact h)]
      · rw [if_neg hb]
  simp only [this]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => by simp

lemma sourcePower_map (P : ProbDist (X × Y × Z)) (φ : X × Y × Z → X' × Y' × Z') (n : ℕ) :
    sourcePower (P.map φ) n = (sourcePower P n).map (fun s i => φ (s i)) := by
  classical
  refine Known.Operational.probDist_eq_of_pmf fun s' => ?_
  rw [ivsk_map_pmf]
  show ∏ i, (P.map φ).pmf (s' i) = ∑ s : Fin n → X × Y × Z, _
  simp only [ivsk_map_pmf]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : (fun i => φ (s i)) = s'
  · rw [if_pos h]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [if_pos (congrFun h i)]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

lemma prod_map_fst {α α' β : Type*} [Fintype α] [Fintype α'] [Fintype β] (Q : ProbDist α)
    (R : ProbDist β) (f : α → α') :
    (Q.map f).prod R = (Q.prod R).map (fun p => (f p.1, p.2)) := by
  classical
  refine Known.Operational.probDist_eq_of_pmf fun ⟨a', b⟩ => ?_
  rw [ivsk_map_pmf, Fintype.sum_prod_type]
  show (Q.map f).pmf a' * R.pmf b = _
  rw [ivsk_map_pmf, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single b]
  · by_cases h : f a = a'
    · rw [if_pos h, if_pos (by rw [h])]; rfl
    · rw [if_neg h, if_neg (fun hh => h (Prod.mk.inj hh).1), zero_mul]
  · intro c _ hc
    exact if_neg fun hh => hc (Prod.mk.inj hh).2
  · intro h; exact absurd (Finset.mem_univ _) h

lemma skrFull_map (P : ProbDist (X × Y × Z)) (φ : X × Y × Z → X' × Y' × Z') (n kRA kRB : ℕ)
    (Pa : ProbDist (Fin kRA)) (Pb : ProbDist (Fin kRB)) :
    skrFull (P.map φ) n kRA kRB Pa Pb =
      (skrFull P n kRA kRB Pa Pb).map (fun w => (fun i => φ (w.1 i), w.2)) := by
  unfold skrFull
  rw [sourcePower_map, prod_map_fst]

/-- **Local processing.** If Alice applies `g`, Bob applies `h`, and Eve's variable is relabelled
    by a map `e` with left inverse `d`, the capacity does not increase. -/
theorem secretKeyCapacity_map_le (P : ProbDist (X × Y × Z)) (g : X → X') (h : Y → Y')
    (e : Z → Z') (d : Z' → Z) (hd : ∀ z, d (e z) = z) :
    secretKeyCapacity (P.map fun w => (g w.1, h w.2.1, e w.2.2)) ≤ secretKeyCapacity P := by
  classical
  refine secretKeyCapacity_le_of_code fun n ε R hc => ?_
  obtain ⟨r, kK, kM, kRA, kRB, Pa, Pb, aliceMsg, bobMsg, keyA, keyB, hkK, h1, h2, h3, hrate, herr,
    hsec⟩ := hc
  let aM : (t : ℕ) → (Fin n → X) → Fin kRA → (Fin t → Fin kM) → Fin kM :=
    fun t x => aliceMsg t fun i => g (x i)
  let bM : (t : ℕ) → (Fin n → Y) → Fin kRB → (Fin t → Fin kM) → Fin kM :=
    fun t y => bobMsg t fun i => h (y i)
  let kA : (Fin n → X) → Fin kRA → (Fin r → Fin kM) → Fin kK := fun x => keyA fun i => g (x i)
  let kB : (Fin n → Y) → Fin kRB → (Fin r → Fin kM) → Fin kK := fun y => keyB fun i => h (y i)
  let Φ : (Fin n → X × Y × Z) × Fin kRA × Fin kRB → (Fin n → X' × Y' × Z') × Fin kRA × Fin kRB :=
    fun w => (fun i => (g (w.1 i).1, h (w.1 i).2.1, e (w.1 i).2.2), w.2)
  have hT : ∀ (t : ℕ) (x : Fin n → X) (y : Fin n → Y) ra rb,
      publicDiscussionTranscript aM bM x y ra rb t =
        publicDiscussionTranscript aliceMsg bobMsg (fun i => g (x i)) (fun i => h (y i)) ra rb t := by
    intro t x y ra rb
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [publicDiscussionTranscript, ih, aM, bM]
  have hTr : ∀ w, skrTrW aM bM r w = skrTrW aliceMsg bobMsg r (Φ w) := fun w => hT r _ _ _ _
  have hKA : ∀ w, skrKAW aM bM kA w = skrKAW aliceMsg bobMsg keyA (Φ w) := fun w => by
    show kA _ _ (skrTrW aM bM r w) = _
    rw [hTr]; rfl
  have hKB : ∀ w, skrKBW aM bM kB w = skrKBW aliceMsg bobMsg keyB (Φ w) := fun w => by
    show kB _ _ (skrTrW aM bM r w) = _
    rw [hTr]; rfl
  have hfull : skrFull (P.map fun w => (g w.1, h w.2.1, e w.2.2)) n kRA kRB Pa Pb =
      (skrFull P n kRA kRB Pa Pb).map Φ := skrFull_map P _ n kRA kRB Pa Pb
  refine ⟨r, kK, kM, kRA, kRB, Pa, Pb, aM, bM, kA, kB, hkK, h1, h2, h3, hrate, ?_, ?_⟩
  · rw [hfull, map_sum_ite _ _ (fun w => skrKAW aliceMsg bobMsg keyA w ≠
      skrKBW aliceMsg bobMsg keyB w)] at herr
    refine le_of_eq_of_le (Finset.sum_congr rfl fun w _ => ?_) herr
    simp only [hKA, hKB]
  · rw [hfull, map_comp_eq] at hsec
    have hdp := condEntropy_le_map_right ((skrFull P n kRA kRB Pa Pb).map
      ((fun w => (skrKAW aliceMsg bobMsg keyA w,
        ((fun i => (w.1 i).2.2), skrTrW aliceMsg bobMsg r w))) ∘ Φ))
      (fun q => ((fun i => d (q.1 i)), q.2))
    rw [map_comp_eq] at hdp
    have e1 : ((Prod.map id fun q : (Fin n → Z') × (Fin r → Fin kM) =>
          ((fun i => d (q.1 i)), q.2)) ∘
        ((fun w => (skrKAW aliceMsg bobMsg keyA w,
          ((fun i => (w.1 i).2.2), skrTrW aliceMsg bobMsg r w))) ∘ Φ)) =
        fun w => (skrKAW aM bM kA w, ((fun i => (w.1 i).2.2), skrTrW aM bM r w)) := by
      funext w
      simp only [Function.comp, Prod.map, id, hKA, hTr, Φ, hd]
    rw [e1] at hdp
    linarith

end Local

end InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropper
