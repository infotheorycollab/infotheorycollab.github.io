import InfoTheory.PaperProofs.ObliviousTransferCapacityBscSupport.PositionLabelConverse

/-!
# Ideal Single-Block Alternating-Reserve Tree (Theorem 1, Step 1)

Formalizes Step 1 of Theorem 1 (`thm:achiev`):
- Halving parity-check list `c_1, ..., c_{L_v}` for any distribution `P_v` on `{0, 1}^m`
  with `u_v = P_v(E ≠ 0) ≤ d ≤ 1/4`.
- Unary prefix-code entropy bound `H(J) ≤ h(u_v) + 2 u_v ≤ h(d) + 2 d`.
- Hit-or-dummy stopping kernel (tester `B = a_v`) and simulator kernel (`B ≠ a_v`) with
  identical public stopping distribution `Pr_{1 - a_v}(T = j | v) = Pr_{a_v}(T = j | v)`.
- Inductive finite-depth tree `T_{m, K}` preserving the public invariant `(P_v, Q_v, r_v)`,
  with drop probability `≤ (2 d)^K` and total ideal check entropy
  `∑_{depth(v) < K} ∑_{j=1}^{L_v} W_v σ_{v,j} h(q_j) ≤ (h(d) + 2 d) / (1 - 2 d)`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.ObliviousTransferCapacityBsc

/-! ### Part 1: Unary Entropy Bound and `𝔽₂` Halving Parity Checks -/

/-- Unary prefix code entropy bound on `Fin L`:
    `H(P) ≤ ∑ j : Fin L, P.pmf j * (j + 1)`. -/
lemma tree_shannonEntropy_le_unary_expect {L : ℕ} (P : ProbDist (Fin L)) :
    shannonEntropy P ≤ ∑ j : Fin L, P.pmf j * ((j.1 + 1 : ℕ) : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hkraft : ∑ j : Fin L, ((2 : ℝ) ^ (j.1 + 1))⁻¹ ≤ 1 := by
    have hgeom : ∀ N : ℕ, ∑ i ∈ Finset.range N, ((1 / 2 : ℝ) ^ (i + 1)) = 1 - (1 / 2 : ℝ) ^ N := by
      intro N
      induction N with
      | zero => simp
      | succ k ihk => rw [Finset.sum_range_succ, ihk]; ring
    have hsum : (∑ j : Fin L, ((2 : ℝ) ^ (j.1 + 1))⁻¹) =
        ∑ i ∈ Finset.range L, ((1 / 2 : ℝ) ^ (i + 1)) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => ((2 : ℝ) ^ (i + 1))⁻¹)]
      refine Finset.sum_congr rfl fun i _ => by rw [one_div, inv_pow]
    rw [hsum, hgeom L]
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ L := by positivity
    linarith
  have hterm : ∀ j : Fin L,
      negPLogP (P.pmf j) - P.pmf j * ((j.1 + 1 : ℕ) : ℝ) ≤
        (((2 : ℝ) ^ (j.1 + 1))⁻¹ - P.pmf j) / Real.log 2 := by
    intro j
    by_cases hp : P.pmf j ≤ 0
    · have hp0 : P.pmf j = 0 := le_antisymm hp (P.nonneg j)
      simp only [hp0, negPLogP, le_refl, ↓reduceIte, zero_mul, sub_zero]
      positivity
    · have hp_pos : 0 < P.pmf j := lt_of_not_ge hp
      have hq_pos : (0 : ℝ) < ((2 : ℝ) ^ (j.1 + 1))⁻¹ := by positivity
      have hln := Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
      have hmul := mul_le_mul_of_nonneg_left hln (le_of_lt hp_pos)
      have hrhs : P.pmf j * (((2 : ℝ) ^ (j.1 + 1))⁻¹ / P.pmf j - 1) =
          ((2 : ℝ) ^ (j.1 + 1))⁻¹ - P.pmf j := by field_simp [ne_of_gt hp_pos]
      rw [hrhs] at hmul
      have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hlog2_pos)
      have hlhs : P.pmf j * Real.log (((2 : ℝ) ^ (j.1 + 1))⁻¹ / P.pmf j) / Real.log 2 =
          negPLogP (P.pmf j) - P.pmf j * ((j.1 + 1 : ℕ) : ℝ) := by
        unfold negPLogP log2
        rw [if_neg (not_le.mpr hp_pos), Real.log_div (ne_of_gt hq_pos) (ne_of_gt hp_pos),
            Real.log_inv, Real.log_pow]
        field_simp [ne_of_gt hlog2_pos]; ring
      linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hterm j)
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_sub_distrib, P.sum_one] at hsum
  have hnonpos : (∑ j : Fin L, ((2 : ℝ) ^ (j.1 + 1))⁻¹ - 1) / Real.log 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hlog2_pos)
  unfold shannonEntropy; linarith

local instance : Std.Commutative xor := ⟨Bool.xor_comm⟩
local instance : Std.Associative xor := ⟨Bool.xor_assoc⟩

/-- `𝔽₂` inner product `⟨c, e⟩` on `Fin m → Bool`. -/
def dotF2 {m : ℕ} (c e : Fin m → Bool) : Bool :=
  Finset.univ.fold xor false fun i : Fin m => c i && e i

lemma dotF2_zero_right {m : ℕ} (c : Fin m → Bool) : dotF2 c (fun _ => false) = false := by
  unfold dotF2
  have h : ∀ (s : Finset (Fin m)), s.fold xor false (fun i => c i && false) = false := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih => rw [Finset.fold_insert ha, ih]; simp
  exact h Finset.univ

/-- For any nonzero `e : Fin m → Bool`, exactly half of `c : Fin m → Bool` satisfy `⟨c, e⟩ = true`. -/
lemma card_dotF2_true {m : ℕ} {e : Fin m → Bool} (he : e ≠ fun _ => false) :
    2 * (Finset.univ.filter (fun c : Fin m → Bool => dotF2 c e = true)).card = 2 ^ m := by
  -- Pick a coordinate i₀ where e i₀ = true; flipping c at i₀ flips dotF2 c e
  have hex : ∃ i₀ : Fin m, e i₀ = true := by
    by_contra h; push_neg at h
    apply he; funext i
    cases hi : e i
    · rfl
    · exact absurd hi (h i)
  obtain ⟨i₀, hi₀⟩ := hex
  let flip : (Fin m → Bool) → (Fin m → Bool) := fun c i => if i = i₀ then !c i else c i
  have hflip_inv : ∀ c, flip (flip c) = c := by
    intro c; funext i; dsimp only [flip]; by_cases h : i = i₀ <;> simp [h]
  have hflip_dot : ∀ c, dotF2 (flip c) e = !dotF2 c e := by
    intro c
    unfold dotF2
    rw [← Finset.insert_erase (Finset.mem_univ i₀)]
    rw [Finset.fold_insert (Finset.notMem_erase i₀ _),
        Finset.fold_insert (Finset.notMem_erase i₀ _)]
    have hrest : (Finset.univ.erase i₀).fold xor false (fun i => flip c i && e i) =
        (Finset.univ.erase i₀).fold xor false (fun i => c i && e i) := by
      refine Finset.fold_congr fun i hi => ?_
      dsimp only [flip]; rw [if_neg (Finset.ne_of_mem_erase hi)]
    rw [hrest]
    dsimp only [flip]
    simp only [↓reduceIte, hi₀, Bool.and_true]
    cases c i₀ <;> cases (Finset.univ.erase i₀).fold xor false (fun i => c i && e i) <;> rfl
  -- Bijection between {c | dotF2 c e = true} and {c | dotF2 c e = false}
  have hcard_eq :
      (Finset.univ.filter (fun c : Fin m → Bool => dotF2 c e = true)).card =
      (Finset.univ.filter (fun c : Fin m → Bool => dotF2 c e = false)).card := by
    refine Finset.card_bij (fun c _ => flip c) ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      rw [hflip_dot c, hc]; rfl
    · intro c₁ _ c₂ _ h
      have := congrArg flip h
      rwa [hflip_inv, hflip_inv] at this
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      refine ⟨flip c, ?_, hflip_inv c⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hflip_dot c, hc]; rfl
  have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m → Bool)))
    (p := fun c => dotF2 c e = true)
  have hneg : (Finset.univ.filter (fun c : Fin m → Bool => ¬ dotF2 c e = true)) =
      Finset.univ.filter (fun c : Fin m → Bool => dotF2 c e = false) := by
    ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; cases dotF2 c e <;> simp
  rw [hneg, ← hcard_eq, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hadd
  omega

/-- **Halving parity check existence (eq. (6))**:
    For any `P : ProbDist (Fin m → Bool)` and any set `S` of nonzero vectors, there exists
    `c : Fin m → Bool` capturing at least half of `P(S)`. -/
lemma exists_halving_check {m : ℕ} (P : ProbDist (Fin m → Bool))
    (S : Finset (Fin m → Bool)) (hS : ∀ e ∈ S, e ≠ fun _ => false) :
    ∃ c : Fin m → Bool,
      (1 / 2 : ℝ) * (∑ e ∈ S, P.pmf e) ≤
        ∑ e ∈ S, if dotF2 c e = true then P.pmf e else 0 := by
  have havg :
      (∑ c : Fin m → Bool, ∑ e ∈ S, if dotF2 c e = true then P.pmf e else 0) =
        ((2 ^ m : ℕ) : ℝ) * ((1 / 2 : ℝ) * ∑ e ∈ S, P.pmf e) := by
    rw [Finset.sum_comm, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ.filter (fun c : Fin m → Bool => dotF2 c e = true)).card : ℝ) =
        ((2 ^ m : ℕ) : ℝ) * (1 / 2 : ℝ) := by
      have h := card_dotF2_true (hS e he)
      have h' : (2 : ℝ) * ((Finset.univ.filter (fun c : Fin m → Bool => dotF2 c e = true)).card : ℝ) =
          ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast h
      linarith
    rw [hcard]
  by_contra h
  push_neg at h
  have hlt : (∑ c : Fin m → Bool, ∑ e ∈ S, if dotF2 c e = true then P.pmf e else 0) <
      ∑ _c : Fin m → Bool, (1 / 2 : ℝ) * ∑ e ∈ S, P.pmf e :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun c _ => h c)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul] at hlt
  linarith

/-- Recursive construction of a finite halving check list for `P` starting from a set `S`
    of nonzero vectors with strictly positive mass (terminating by decreasing `S.card`). -/
noncomputable def buildHalvingChecks {m : ℕ} (P : ProbDist (Fin m → Bool))
    (S : Finset (Fin m → Bool)) (hS : ∀ e ∈ S, (e ≠ fun _ => false) ∧ 0 < P.pmf e) :
    List (Fin m → Bool) :=
  if hne : S.Nonempty then
    let c := Classical.choose (exists_halving_check P S (fun e he => (hS e he).1))
    let S' := S.filter (fun e => dotF2 c e = false)
    c :: buildHalvingChecks P S' (fun e he => hS e (Finset.mem_filter.mp he).1)
  else []
termination_by S.card
decreasing_by
  have hc := Classical.choose_spec (exists_halving_check P S (fun e he => (hS e he).1))
  have hpos : 0 < ∑ e ∈ S, P.pmf e := Finset.sum_pos (fun e he => (hS e he).2) hne
  have hhit_pos : 0 < ∑ e ∈ S, if dotF2 (Classical.choose (exists_halving_check P S (fun e he => (hS e he).1))) e = true then P.pmf e else 0 := by
    linarith
  have hex : ∃ e ∈ S, dotF2 (Classical.choose (exists_halving_check P S (fun e he => (hS e he).1))) e = true := by
    by_contra hno; push_neg at hno
    have h0 : (∑ e ∈ S, if dotF2 (Classical.choose (exists_halving_check P S (fun e he => (hS e he).1))) e = true then P.pmf e else 0) = 0 :=
      Finset.sum_eq_zero fun e he => if_neg (hno e he)
    linarith
  obtain ⟨e₀, he₀S, he₀hit⟩ := hex
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ S, ?_⟩)
  intro heq
  have hmem : e₀ ∈ S.filter (fun e => dotF2 (Classical.choose (exists_halving_check P S (fun e he => (hS e he).1))) e = false) :=
    heq.symm ▸ he₀S
  have hf : dotF2 (Classical.choose (exists_halving_check P S (fun e he => (hS e he).1))) e₀ = false :=
    (Finset.mem_filter.mp hmem).2
  rw [he₀hit] at hf; cases hf

/-- The support of nonzero elements of `P`. -/
noncomputable def nonzeroSupport {m : ℕ} (P : ProbDist (Fin m → Bool)) : Finset (Fin m → Bool) :=
  Finset.univ.filter (fun e => e ≠ (fun _ => false) ∧ 0 < P.pmf e)

/-- Halving check list for `P : ProbDist (Fin m → Bool)`. -/
noncomputable def halvingCheckList {m : ℕ} (P : ProbDist (Fin m → Bool)) : List (Fin m → Bool) :=
  buildHalvingChecks P (nonzeroSupport P) (fun e he => (Finset.mem_filter.mp he).2)

/-- Remaining nonzero set after the first `j` checks in a list `cs`. -/
def remainingSet {m : ℕ} (S : Finset (Fin m → Bool)) (cs : List (Fin m → Bool)) (j : ℕ) :
    Finset (Fin m → Bool) :=
  S.filter (fun e => ∀ (i : ℕ) (_hij : i < j) (hil : i < cs.length), dotF2 (cs.get ⟨i, hil⟩) e = false)

/-- After all checks in `buildHalvingChecks P S hS`, no vector in `S` survives. -/
lemma buildHalvingChecks_exhausts {m : ℕ} (P : ProbDist (Fin m → Bool))
    (S : Finset (Fin m → Bool)) (hS : ∀ e ∈ S, (e ≠ fun _ => false) ∧ 0 < P.pmf e) :
    ∀ e ∈ S, ∃ i : Fin (buildHalvingChecks P S hS).length,
      dotF2 ((buildHalvingChecks P S hS).get i) e = true := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    rw [buildHalvingChecks]
    by_cases hne : S.Nonempty
    · rw [dif_pos hne]
      set c := Classical.choose (exists_halving_check P S (fun e he => (hS e he).1))
      set S' := S.filter (fun e => dotF2 c e = false)
      have hcard_lt : S'.card < k := by
        rw [← hn]
        have hc := Classical.choose_spec (exists_halving_check P S (fun e he => (hS e he).1))
        have hpos : 0 < ∑ e ∈ S, P.pmf e := Finset.sum_pos (fun e he => (hS e he).2) hne
        have hhit_pos : 0 < ∑ e ∈ S, if dotF2 c e = true then P.pmf e else 0 := by linarith
        have hex : ∃ e ∈ S, dotF2 c e = true := by
          by_contra hno; push_neg at hno
          have h0 : (∑ e ∈ S, if dotF2 c e = true then P.pmf e else 0) = 0 :=
            Finset.sum_eq_zero fun e he => by simp [hno e he]
          linarith
        obtain ⟨e₀, he₀S, he₀hit⟩ := hex
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ S, ?_⟩)
        intro heq
        have hmem : e₀ ∈ S' := heq.symm ▸ he₀S
        have hf : dotF2 c e₀ = false := (Finset.mem_filter.mp hmem).2
        rw [he₀hit] at hf; cases hf
      intro e heS
      by_cases hhit : dotF2 c e = true
      · exact ⟨⟨0, by simp⟩, by simpa [c] using hhit⟩
      · have hmiss : dotF2 c e = false := by cases h : dotF2 c e <;> simp_all
        have heS' : e ∈ S' := Finset.mem_filter.mpr ⟨heS, hmiss⟩
        obtain ⟨i, hi⟩ := ih S'.card hcard_lt S' (fun e' he' => hS e' (Finset.mem_filter.mp he').1) rfl e heS'
        exact ⟨⟨i.1 + 1, Nat.succ_lt_succ i.2⟩, by simpa [c, S'] using hi⟩
    · rw [dif_neg hne]
      intro e heS
      exact absurd ⟨e, heS⟩ hne

/-- Halving property of `buildHalvingChecks P S hS`: surviving mass after `j` checks
    is at most `2^{-j} * P(S)`. -/
lemma buildHalvingChecks_mass_decay {m : ℕ} (P : ProbDist (Fin m → Bool))
    (S : Finset (Fin m → Bool)) (hS : ∀ e ∈ S, (e ≠ fun _ => false) ∧ 0 < P.pmf e) :
    ∀ j : ℕ,
      (∑ e ∈ remainingSet S (buildHalvingChecks P S hS) j, P.pmf e) ≤
        ((1 / 2 : ℝ) ^ j) * ∑ e ∈ S, P.pmf e := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    intro j
    cases j with
    | zero =>
      simp only [pow_zero, one_mul, remainingSet]
      have : S.filter (fun e => ∀ (i : ℕ) (_hij : i < 0) (hil : i < (buildHalvingChecks P S hS).length),
          dotF2 ((buildHalvingChecks P S hS).get ⟨i, hil⟩) e = false) = S := by ext e; simp
      rw [this]
    | succ j' =>
      rw [buildHalvingChecks]
      by_cases hne : S.Nonempty
      · rw [dif_pos hne]
        set c := Classical.choose (exists_halving_check P S (fun e he => (hS e he).1))
        set S' := S.filter (fun e => dotF2 c e = false)
        have hc := Classical.choose_spec (exists_halving_check P S (fun e he => (hS e he).1))
        have hS'_mass : ∑ e ∈ S', P.pmf e ≤ (1 / 2 : ℝ) * ∑ e ∈ S, P.pmf e := by
          have hsplit : (∑ e ∈ S, if dotF2 c e = true then P.pmf e else 0) +
              (∑ e ∈ S', P.pmf e) = ∑ e ∈ S, P.pmf e := by
            dsimp only [S']
            rw [Finset.sum_filter, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun e _ => by cases dotF2 c e <;> simp
          linarith
        have hcard_lt : S'.card < k := by
          rw [← hn]
          have hpos : 0 < ∑ e ∈ S, P.pmf e := Finset.sum_pos (fun e he => (hS e he).2) hne
          have hhit_pos : 0 < ∑ e ∈ S, if dotF2 c e = true then P.pmf e else 0 := by linarith
          have hex : ∃ e ∈ S, dotF2 c e = true := by
            by_contra hno; push_neg at hno
            have h0 : (∑ e ∈ S, if dotF2 c e = true then P.pmf e else 0) = 0 :=
              Finset.sum_eq_zero fun e he => by simp [hno e he]
            linarith
          obtain ⟨e₀, he₀S, he₀hit⟩ := hex
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ S, ?_⟩)
          intro heq
          have hmem : e₀ ∈ S' := heq.symm ▸ he₀S
          have hf : dotF2 c e₀ = false := (Finset.mem_filter.mp hmem).2
          rw [he₀hit] at hf; cases hf
        have hrem_eq :
            remainingSet S (c :: buildHalvingChecks P S' (fun e he => hS e (Finset.mem_filter.mp he).1)) (j' + 1) =
            remainingSet S' (buildHalvingChecks P S' (fun e he => hS e (Finset.mem_filter.mp he).1)) j' := by
          ext e
          simp only [remainingSet, S', Finset.mem_filter, List.length_cons]
          constructor
          · rintro ⟨heS, hall⟩
            refine ⟨⟨heS, ?_⟩, ?_⟩
            · exact hall 0 (Nat.succ_pos _) (Nat.succ_pos _)
            · intro i hij hil
              exact hall (i + 1) (Nat.succ_lt_succ hij) (Nat.succ_lt_succ hil)
          · rintro ⟨⟨heS, h0⟩, hall⟩
            refine ⟨heS, ?_⟩
            intro i hij hil
            cases i with
            | zero => simpa using h0
            | succ r =>
              exact hall r (Nat.lt_of_succ_lt_succ hij) (Nat.lt_of_succ_lt_succ hil)
        rw [hrem_eq]
        have hrec := ih S'.card hcard_lt S' (fun e he => hS e (Finset.mem_filter.mp he).1) rfl j'
        calc ∑ e ∈ remainingSet S' (buildHalvingChecks P S' _) j', P.pmf e
            ≤ (1 / 2 : ℝ) ^ j' * ∑ e ∈ S', P.pmf e := hrec
          _ ≤ (1 / 2 : ℝ) ^ j' * ((1 / 2 : ℝ) * ∑ e ∈ S, P.pmf e) :=
              mul_le_mul_of_nonneg_left hS'_mass (by positivity)
          _ = (1 / 2 : ℝ) ^ (j' + 1) * ∑ e ∈ S, P.pmf e := by rw [pow_succ]; ring
      · rw [dif_neg hne]
        have hSempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        simp [hSempty, remainingSet]

/-! ### Part 2: First-Hit Entropy Bound and Single-Node Alternating-Reserve Step -/

/-- Noise mass `u(P) = P(E ≠ 0)` of a distribution `P` on `Fin m → Bool`. -/
noncomputable def nonzeroMass {m : ℕ} (P : ProbDist (Fin m → Bool)) : ℝ :=
  ∑ e : Fin m → Bool, if e ≠ (fun _ => false) then P.pmf e else 0

lemma nonzeroMass_eq_sum_support {m : ℕ} (P : ProbDist (Fin m → Bool)) :
    nonzeroMass P = ∑ e ∈ nonzeroSupport P, P.pmf e := by
  unfold nonzeroMass nonzeroSupport
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hne : e ≠ fun _ => false
  · by_cases hpos : 0 < P.pmf e
    · simp [hne, hpos]
    · have h0 : P.pmf e = 0 := le_antisymm (not_lt.mp hpos) (P.nonneg e)
      simp [hne, hpos, h0]
  · simp [hne]

/-- Conditional hit probability `q_j = P(⟨c_j, E⟩ = 1 | ∀ i < j, ⟨c_i, E⟩ = 0)` for check `j`
    in a list `cs`. -/
noncomputable def checkSurvProb {m : ℕ} (P : ProbDist (Fin m → Bool))
    (cs : List (Fin m → Bool)) (j : ℕ) : ℝ :=
  ∑ e : Fin m → Bool,
    if ∀ (i : ℕ) (_hij : i < j) (hil : i < cs.length), dotF2 (cs.get ⟨i, hil⟩) e = false
    then P.pmf e else 0

noncomputable def checkHitMass {m : ℕ} (P : ProbDist (Fin m → Bool))
    (cs : List (Fin m → Bool)) (j : Fin cs.length) : ℝ :=
  ∑ e : Fin m → Bool,
    if (∀ i : Fin j.1, dotF2 (cs.get ⟨i.1, lt_trans i.2 j.2⟩) e = false) ∧
       dotF2 (cs.get j) e = true
    then P.pmf e else 0

noncomputable def checkCondHitProb {m : ℕ} (P : ProbDist (Fin m → Bool))
    (cs : List (Fin m → Bool)) (j : Fin cs.length) : ℝ :=
  if checkSurvProb P cs j.1 = 0 then 0 else checkHitMass P cs j / checkSurvProb P cs j.1

lemma checkSurvProb_ge_zero_mass {m : ℕ} (P : ProbDist (Fin m → Bool))
    (cs : List (Fin m → Bool)) (j : ℕ) :
    1 - nonzeroMass P ≤ checkSurvProb P cs j := by
  have h0 : 1 - nonzeroMass P = P.pmf (fun _ => false) := by
    unfold nonzeroMass
    have hsum := P.sum_one
    rw [← Finset.add_sum_erase Finset.univ P.pmf (Finset.mem_univ (fun _ => false))] at hsum
    have hne : (∑ e : Fin m → Bool, if e ≠ (fun _ => false) then P.pmf e else 0) =
        ∑ e ∈ Finset.univ.erase (fun _ => false), P.pmf e := by
      rw [← Finset.sum_filter]
      congr 1; ext e; simp
    linarith
  rw [h0]
  unfold checkSurvProb
  have hle := Finset.single_le_sum
    (f := fun e : Fin m → Bool =>
      if ∀ (i : ℕ) (_hij : i < j) (hil : i < cs.length), dotF2 (cs.get ⟨i, hil⟩) e = false
      then P.pmf e else 0)
    (fun e _ => by split_ifs; exact P.nonneg e; exact le_rfl)
    (Finset.mem_univ (fun _ : Fin m => false))
  have hall : ∀ (i : ℕ) (_hij : i < j) (hil : i < cs.length),
      dotF2 (cs.get ⟨i, hil⟩) (fun _ => false) = false :=
    fun _ _ _ => dotF2_zero_right _
  rwa [if_pos hall] at hle

lemma checkCondHitProb_le_nonzeroMass {m : ℕ} (P : ProbDist (Fin m → Bool))
    (cs : List (Fin m → Bool)) (j : Fin cs.length) (hu : nonzeroMass P ≤ 1 / 4) :
    checkCondHitProb P cs j ≤ nonzeroMass P := by
  have hsurv_ge : 1 - nonzeroMass P ≤ checkSurvProb P cs j.1 := checkSurvProb_ge_zero_mass P cs j.1
  have hsurv_pos : 0 < checkSurvProb P cs j.1 := by linarith
  unfold checkCondHitProb
  rw [if_neg (ne_of_gt hsurv_pos), div_le_iff₀ hsurv_pos]
  -- checkHitMass ≤ checkSurvProb - P(0^m) = checkSurvProb - (1 - nonzeroMass)
  have h0_eq : 1 - nonzeroMass P = P.pmf (fun _ => false) := by
    unfold nonzeroMass
    have hsum := P.sum_one
    rw [← Finset.add_sum_erase Finset.univ P.pmf (Finset.mem_univ (fun _ => false))] at hsum
    have hne : (∑ e : Fin m → Bool, if e ≠ (fun _ => false) then P.pmf e else 0) =
        ∑ e ∈ Finset.univ.erase (fun _ => false), P.pmf e := by
      rw [← Finset.sum_filter]; congr 1; ext e; simp
    linarith
  have hhit_le : checkHitMass P cs j ≤ checkSurvProb P cs j.1 - P.pmf (fun _ => false) := by
    have hsum_le : checkHitMass P cs j + P.pmf (fun _ => false) ≤ checkSurvProb P cs j.1 := by
      unfold checkHitMass checkSurvProb
      have h0_not_hit : ¬ ((∀ i : Fin j.1, dotF2 (cs.get ⟨i.1, lt_trans i.2 j.2⟩) (fun _ => false) = false) ∧
          dotF2 (cs.get j) (fun _ => false) = true) := by
        simp [dotF2_zero_right]
      have h1 : (∑ e : Fin m → Bool,
            if (∀ i : Fin j.1, dotF2 (cs.get ⟨i.1, lt_trans i.2 j.2⟩) e = false) ∧
               dotF2 (cs.get j) e = true then P.pmf e else 0) + P.pmf (fun _ => false) =
          ∑ e : Fin m → Bool,
            if ((∀ i : Fin j.1, dotF2 (cs.get ⟨i.1, lt_trans i.2 j.2⟩) e = false) ∧
                dotF2 (cs.get j) e = true) ∨ e = (fun _ => false)
            then P.pmf e else 0 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (fun _ => false)),
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (fun _ => false))]
        simp only [h0_not_hit, ↓reduceIte, zero_add, or_true]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun e he => ?_
        have hne : e ≠ fun _ => false := Finset.ne_of_mem_erase he
        simp [hne]
      rw [h1]
      refine Finset.sum_le_sum fun e _ => ?_
      by_cases hcond : ((∀ i : Fin j.1, dotF2 (cs.get ⟨i.1, lt_trans i.2 j.2⟩) e = false) ∧
          dotF2 (cs.get j) e = true) ∨ e = (fun _ => false)
      · rw [if_pos hcond]
        have hsurv_e : ∀ (i : ℕ) (_hij : i < j.1) (hil : i < cs.length),
            dotF2 (cs.get ⟨i, hil⟩) e = false := by
          rcases hcond with ⟨hall, _⟩ | rfl
          · intro i hij _; exact hall ⟨i, hij⟩
          · intro _ _ _; exact dotF2_zero_right _
        rw [if_pos hsurv_e]
      · rw [if_neg hcond]
        split_ifs; exact P.nonneg e; exact le_rfl
    linarith
  have hsurv_le1 : checkSurvProb P cs j.1 ≤ 1 := by
    calc checkSurvProb P cs j.1 ≤ ∑ e : Fin m → Bool, P.pmf e :=
          Finset.sum_le_sum fun e _ => by split_ifs; exact le_rfl; exact P.nonneg e
      _ = 1 := P.sum_one
  nlinarith

/-- Node survival probability `σ_j = ∏_{i < j} (1 - 2 q_i)` inside a node. -/
noncomputable def nodeSigma {m : ℕ} (P : ProbDist (Fin m → Bool))
    (cs : List (Fin m → Bool)) (j : ℕ) : ℝ :=
  ∏ i ∈ Finset.range (min j cs.length),
    if hi : i < cs.length then (1 - 2 * checkCondHitProb P cs ⟨i, hi⟩) else 1

/-- **Per-node entropy cost bound (eq. (9))**:
    For the halving check list `cs = halvingCheckList P` with `nonzeroMass P ≤ d ≤ 1/4`,
    `∑ j : Fin cs.length, nodeSigma P cs j.1 * binaryEntropy (checkCondHitProb P cs j) ≤ h(d) + 2 d`. -/
theorem node_check_entropy_le {m : ℕ} (P : ProbDist (Fin m → Bool))
    {d : ℝ} (hd : d ≤ 1 / 4) (hu : nonzeroMass P ≤ d) :
    let cs := halvingCheckList P
    ∑ j : Fin cs.length, nodeSigma P cs j.1 * binaryEntropy (checkCondHitProb P cs j) ≤
      binaryEntropy d + 2 * d := by
  dsimp only
  set cs := halvingCheckList P
  set u := nonzeroMass P
  have hu0 : 0 ≤ u := Finset.sum_nonneg fun e _ => by split_ifs; exact P.nonneg e; exact le_rfl
  have hu4 : u ≤ 1 / 4 := le_trans hu hd
  -- Step 1: nodeSigma P cs j ≤ checkSurvProb P cs j = ∏_{i < j} (1 - q_i)
  have hsurv_step : ∀ j : Fin cs.length,
      checkSurvProb P cs (j.1 + 1) = checkSurvProb P cs j.1 * (1 - checkCondHitProb P cs j) := by
    intro j
    have hsurv_pos : 0 < checkSurvProb P cs j.1 := by linarith [checkSurvProb_ge_zero_mass P cs j.1]
    unfold checkCondHitProb
    rw [if_neg (ne_of_gt hsurv_pos)]
    have hsplit : checkSurvProb P cs (j.1 + 1) + checkHitMass P cs j = checkSurvProb P cs j.1 := by
      unfold checkSurvProb checkHitMass
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hall : ∀ i : Fin j.1, dotF2 (cs.get ⟨i.1, lt_trans i.2 j.2⟩) e = false
      · have hsurv0 : ∀ (i : ℕ) (_hij : i < j.1) (hil : i < cs.length),
            dotF2 (cs.get ⟨i, hil⟩) e = false :=
          fun i hij _ => hall ⟨i, hij⟩
        by_cases hj : dotF2 (cs.get j) e = true
        · have hnot : ¬ ∀ (i : ℕ) (_hij : i < j.1 + 1) (hil : i < cs.length),
              dotF2 (cs.get ⟨i, hil⟩) e = false := by
            intro h
            have h' := h j.1 (Nat.lt_succ_self j.1) j.2
            change dotF2 (cs.get j) e = false at h'
            rw [hj] at h'; cases h'
          rw [if_neg hnot, if_pos ⟨hall, hj⟩, if_pos hsurv0, zero_add]
        · have hjf : dotF2 (cs.get j) e = false := by cases h : dotF2 (cs.get j) e <;> simp_all
          have hsurv1 : ∀ (i : ℕ) (_hij : i < j.1 + 1) (hil : i < cs.length),
              dotF2 (cs.get ⟨i, hil⟩) e = false := by
            intro i hij hil
            by_cases hi : i < j.1
            · exact hall ⟨i, hi⟩
            · have hi_eq : i = j.1 := by omega
              have hfin : (⟨i, hil⟩ : Fin cs.length) = j := Fin.ext hi_eq
              rw [hfin]; exact hjf
          rw [if_pos hsurv1, if_neg (fun h => hj h.2), if_pos hsurv0, add_zero]
      · have hnot0 : ¬ ∀ (i : ℕ) (_hij : i < j.1) (hil : i < cs.length),
            dotF2 (cs.get ⟨i, hil⟩) e = false := by
          intro h; exact hall (fun i => h i.1 i.2 (lt_trans i.2 j.2))
        have hnot1 : ¬ ∀ (i : ℕ) (_hij : i < j.1 + 1) (hil : i < cs.length),
            dotF2 (cs.get ⟨i, hil⟩) e = false := by
          intro h; exact hall (fun i => h i.1 (Nat.lt_succ_of_lt i.2) (lt_trans i.2 j.2))
        rw [if_neg hnot1, if_neg (fun h => hall h.1), if_neg hnot0, add_zero]
    field_simp [ne_of_gt hsurv_pos]; linarith
  have hsigma_le : ∀ j ≤ cs.length, nodeSigma P cs j ≤ checkSurvProb P cs j := by
    intro j hj
    induction j with
    | zero =>
      simp only [nodeSigma, Nat.zero_min, Finset.range_zero, Finset.prod_empty]
      have h0 : checkSurvProb P cs 0 = 1 := by
        unfold checkSurvProb; simp [P.sum_one]
      rw [h0]
    | succ n ih =>
      have hn_lt : n < cs.length := hj
      have hih := ih (le_of_lt hn_lt)
      have hsig_succ : nodeSigma P cs (n + 1) =
          nodeSigma P cs n * (1 - 2 * checkCondHitProb P cs ⟨n, hn_lt⟩) := by
        unfold nodeSigma
        rw [min_eq_left hj, min_eq_left (le_of_lt hn_lt), Finset.prod_range_succ, dif_pos hn_lt]
      rw [hsig_succ, hsurv_step ⟨n, hn_lt⟩]
      have hq_nn : 0 ≤ checkCondHitProb P cs ⟨n, hn_lt⟩ := by
        unfold checkCondHitProb
        split_ifs
        · exact le_rfl
        · exact div_nonneg (Finset.sum_nonneg fun e _ => by split_ifs; exact P.nonneg e; exact le_rfl)
            (Finset.sum_nonneg fun e _ => by split_ifs; exact P.nonneg e; exact le_rfl)
      have hq_le : checkCondHitProb P cs ⟨n, hn_lt⟩ ≤ 1 / 4 :=
        le_trans (checkCondHitProb_le_nonzeroMass P cs ⟨n, hn_lt⟩ hu4) hu4
      have hsig_nn : 0 ≤ nodeSigma P cs n := by
        unfold nodeSigma
        refine Finset.prod_nonneg fun i hi => ?_
        split_ifs with hlt
        · linarith [checkCondHitProb_le_nonzeroMass P cs ⟨i, hlt⟩ hu4]
        · exact zero_le_one
      nlinarith
  -- Step 2: ∑ j, checkSurvProb P cs j * h(q_j) = H(firstHit) ≤ h(u) + 2 u ≤ h(d) + 2 d
  have hsum_le_surv :
      (∑ j : Fin cs.length, nodeSigma P cs j.1 * binaryEntropy (checkCondHitProb P cs j)) ≤
        ∑ j : Fin cs.length, checkSurvProb P cs j.1 * binaryEntropy (checkCondHitProb P cs j) := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hq0 : 0 ≤ checkCondHitProb P cs j := by
      unfold checkCondHitProb; split_ifs
      · exact le_rfl
      · exact div_nonneg (Finset.sum_nonneg fun e _ => by split_ifs; exact P.nonneg e; exact le_rfl)
          (Finset.sum_nonneg fun e _ => by split_ifs; exact P.nonneg e; exact le_rfl)
    have hq1 : checkCondHitProb P cs j ≤ 1 :=
      le_trans (checkCondHitProb_le_nonzeroMass P cs j hu4) (by linarith)
    exact mul_le_mul_of_nonneg_right (hsigma_le j.1 (le_of_lt j.2)) (binaryEntropy_nonneg _ hq0 hq1)
  -- Exact telescoping of ∑ j, checkSurvProb j * h(q_j) = H(J) where J ∈ Option (Fin cs.length):
  -- For each j, checkSurvProb j * h(q_j) = negPLogP(checkHitMass j) + negPLogP(checkSurvProb (j+1)) - negPLogP(checkSurvProb j)!
  have hchain_step : ∀ j : Fin cs.length,
      checkSurvProb P cs j.1 * binaryEntropy (checkCondHitProb P cs j) =
        negPLogP (checkHitMass P cs j) + negPLogP (checkSurvProb P cs (j.1 + 1)) -
          negPLogP (checkSurvProb P cs j.1) := by
    intro j
    have hsurv_pos : 0 < checkSurvProb P cs j.1 := by linarith [checkSurvProb_ge_zero_mass P cs j.1]
    have hsurv1_pos : 0 < checkSurvProb P cs (j.1 + 1) := by linarith [checkSurvProb_ge_zero_mass P cs (j.1 + 1)]
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    set s := checkSurvProb P cs j.1
    set m_j := checkHitMass P cs j
    set s1 := checkSurvProb P cs (j.1 + 1)
    have hsum_ms : m_j + s1 = s := by
      have h := hsurv_step j
      unfold checkCondHitProb at h
      rw [if_neg (ne_of_gt hsurv_pos)] at h
      change s1 = s * (1 - m_j / s) at h
      field_simp [ne_of_gt hsurv_pos] at h
      linarith
    have hq_eq : checkCondHitProb P cs j = m_j / s := by
      unfold checkCondHitProb; rw [if_neg (ne_of_gt hsurv_pos)]
    have h1mq_eq : 1 - checkCondHitProb P cs j = s1 / s := by
      rw [hq_eq]; field_simp [ne_of_gt hsurv_pos]; linarith
    unfold binaryEntropy
    rw [hq_eq, show 1 - m_j / s = s1 / s by rw [← hq_eq, h1mq_eq]]
    have hmul_s1 : s * negPLogP (s1 / s) = negPLogP s1 + s1 * log2 s := by
      unfold negPLogP log2
      rw [if_neg (not_le.mpr (div_pos hsurv1_pos hsurv_pos)), if_neg (not_le.mpr hsurv1_pos),
          Real.log_div (ne_of_gt hsurv1_pos) (ne_of_gt hsurv_pos)]
      field_simp [ne_of_gt hsurv_pos, hlog2]; ring
    have hmul_mj : s * negPLogP (m_j / s) = negPLogP m_j + m_j * log2 s := by
      by_cases hm0 : m_j ≤ 0
      · have h0 : m_j = 0 := le_antisymm hm0
          (Finset.sum_nonneg fun e _ => by split_ifs; exact P.nonneg e; exact le_rfl)
        simp [h0, negPLogP]
      · have hm_pos : 0 < m_j := lt_of_not_ge hm0
        unfold negPLogP log2
        rw [if_neg (not_le.mpr (div_pos hm_pos hsurv_pos)), if_neg (not_le.mpr hm_pos),
            Real.log_div (ne_of_gt hm_pos) (ne_of_gt hsurv_pos)]
        field_simp [ne_of_gt hsurv_pos, hlog2]; ring
    rw [mul_add, hmul_mj, hmul_s1]
    have hns : negPLogP s = -s * log2 s := by unfold negPLogP; rw [if_neg (not_le.mpr hsurv_pos)]
    have hms_log : m_j * log2 s + s1 * log2 s = s * log2 s := by rw [← add_mul, hsum_ms]
    rw [hns]; linarith
  have htele :
      (∑ j : Fin cs.length, checkSurvProb P cs j.1 * binaryEntropy (checkCondHitProb P cs j)) =
        (∑ j : Fin cs.length, negPLogP (checkHitMass P cs j)) +
          negPLogP (checkSurvProb P cs cs.length) := by
    simp_rw [hchain_step]
    have hsplit : (∑ j : Fin cs.length,
        (negPLogP (checkHitMass P cs j) + negPLogP (checkSurvProb P cs (j.1 + 1)) -
          negPLogP (checkSurvProb P cs j.1))) =
      (∑ j : Fin cs.length, negPLogP (checkHitMass P cs j)) +
      (∑ j : Fin cs.length, (negPLogP (checkSurvProb P cs (j.1 + 1)) - negPLogP (checkSurvProb P cs j.1))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun i => negPLogP (checkSurvProb P cs (i + 1)) - negPLogP (checkSurvProb P cs i))]
    rw [Finset.sum_range_sub (fun i => negPLogP (checkSurvProb P cs i)) cs.length]
    have h0 : checkSurvProb P cs 0 = 1 := by unfold checkSurvProb; simp [P.sum_one]
    rw [h0]
    have hn1 : negPLogP 1 = 0 := by unfold negPLogP log2; simp
    rw [hn1, sub_zero]
  -- Now checkSurvProb P cs cs.length = 1 - u (since buildHalvingChecks_exhausts!)
  have hsurv_end : checkSurvProb P cs cs.length = 1 - u := by
    have h0_eq : 1 - u = P.pmf (fun _ => false) := by
      dsimp only [u]; unfold nonzeroMass
      have hsum := P.sum_one
      rw [← Finset.add_sum_erase Finset.univ P.pmf (Finset.mem_univ (fun _ => false))] at hsum
      have hne : (∑ e : Fin m → Bool, if e ≠ (fun _ => false) then P.pmf e else 0) =
          ∑ e ∈ Finset.univ.erase (fun _ => false), P.pmf e := by
        rw [← Finset.sum_filter]; congr 1; ext e; simp
      linarith
    rw [h0_eq]
    unfold checkSurvProb
    rw [Finset.sum_eq_single (fun _ : Fin m => false)]
    · have hall : ∀ (i : ℕ) (_hij : i < cs.length) (hil : i < cs.length),
          dotF2 (cs.get ⟨i, hil⟩) (fun _ => false) = false :=
        fun _ _ _ => dotF2_zero_right _
      rw [if_pos hall]
    · intro e _ he
      by_cases hpos : 0 < P.pmf e
      · have hmem : e ∈ nonzeroSupport P := Finset.mem_filter.mpr ⟨Finset.mem_univ e, he, hpos⟩
        obtain ⟨i, hi⟩ := buildHalvingChecks_exhausts P (nonzeroSupport P)
          (fun e' he' => (Finset.mem_filter.mp he').2) e hmem
        have hnot : ¬ ∀ (j : ℕ) (_hij : j < cs.length) (hjl : j < cs.length),
            dotF2 (cs.get ⟨j, hjl⟩) e = false := by
          intro hall
          have h := hall i.1 i.2 i.2
          change dotF2 ((buildHalvingChecks P (nonzeroSupport P) (fun e' he' => (Finset.mem_filter.mp he').2)).get i) e = false at h
          rw [hi] at h; cases h
        rw [if_neg hnot]
      · have h0 : P.pmf e = 0 := le_antisymm (not_lt.mp hpos) (P.nonneg e)
        simp [h0]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Sum of checkHitMass = u
  have hsum_hit : ∑ j : Fin cs.length, checkHitMass P cs j = u := by
    have htele2 : ∀ L ≤ cs.length,
        ∑ i ∈ Finset.range L, (if hi : i < cs.length then checkHitMass P cs ⟨i, hi⟩ else 0) =
          checkSurvProb P cs 0 - checkSurvProb P cs L := by
      intro L hL
      induction L with
      | zero => simp
      | succ n ih =>
        have hn_lt : n < cs.length := Nat.lt_of_succ_le hL
        rw [Finset.sum_range_succ, ih (le_of_lt hn_lt), dif_pos hn_lt]
        have h := hsurv_step ⟨n, hn_lt⟩
        have hsurv_pos : 0 < checkSurvProb P cs n := by linarith [checkSurvProb_ge_zero_mass P cs n]
        unfold checkCondHitProb at h
        rw [if_neg (ne_of_gt hsurv_pos)] at h
        field_simp [ne_of_gt hsurv_pos] at h
        linarith
    have h1 := htele2 cs.length le_rfl
    have h0 : checkSurvProb P cs 0 = 1 := by unfold checkSurvProb; simp [P.sum_one]
    rw [h0, hsurv_end] at h1
    have hfin_eq : (∑ j : Fin cs.length, checkHitMass P cs j) =
        ∑ i ∈ Finset.range cs.length, (if hi : i < cs.length then checkHitMass P cs ⟨i, hi⟩ else 0) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => if hi : i < cs.length then checkHitMass P cs ⟨i, hi⟩ else 0)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dif_pos j.2]
    linarith
  -- Let's bound ∑ j, negPLogP (checkHitMass j) + negPLogP (1 - u) ≤ h(u) + 2 u!
  have hH_bound :
      (∑ j : Fin cs.length, negPLogP (checkHitMass P cs j)) + negPLogP (1 - u) ≤
        binaryEntropy u + 2 * u := by
    by_cases hu_zero : u = 0
    · have hhit0 : ∀ j : Fin cs.length, checkHitMass P cs j = 0 := by
        intro j
        have hle : checkHitMass P cs j ≤ ∑ i : Fin cs.length, checkHitMass P cs i :=
          Finset.single_le_sum (f := fun i => checkHitMass P cs i)
            (fun i _ => Finset.sum_nonneg fun e _ => by split_ifs; exact P.nonneg e; exact le_rfl)
            (Finset.mem_univ j)
        exact le_antisymm (by linarith) (Finset.sum_nonneg fun e _ => by split_ifs; exact P.nonneg e; exact le_rfl)
      simp [hu_zero, hhit0, negPLogP, log2, binaryEntropy_zero]
    · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu_zero)
      let P_J : ProbDist (Fin cs.length) :=
        { pmf := fun j => checkHitMass P cs j / u
          nonneg := fun j => div_nonneg (Finset.sum_nonneg fun e _ => by split_ifs; exact P.nonneg e; exact le_rfl) (le_of_lt hu_pos)
          sum_one := by rw [← Finset.sum_div, hsum_hit, div_self (ne_of_gt hu_pos)] }
      have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
      have hsplit_u : (∑ j : Fin cs.length, negPLogP (checkHitMass P cs j)) =
          negPLogP u + u * shannonEntropy P_J := by
        unfold shannonEntropy
        rw [Finset.mul_sum]
        have hterm : ∀ j : Fin cs.length,
            u * negPLogP (P_J.pmf j) = negPLogP (checkHitMass P cs j) + checkHitMass P cs j * log2 u := by
          intro j
          by_cases hm0 : checkHitMass P cs j ≤ 0
          · have h0 : checkHitMass P cs j = 0 := le_antisymm hm0
              (Finset.sum_nonneg fun e _ => by split_ifs; exact P.nonneg e; exact le_rfl)
            simp [P_J, h0, negPLogP]
          · have hm_pos : 0 < checkHitMass P cs j := lt_of_not_ge hm0
            unfold negPLogP log2 P_J
            dsimp only
            rw [if_neg (not_le.mpr (div_pos hm_pos hu_pos)), if_neg (not_le.mpr hm_pos),
                Real.log_div (ne_of_gt hm_pos) (ne_of_gt hu_pos)]
            field_simp [ne_of_gt hu_pos, hlog2]; ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_hit]
        have hnu : negPLogP u = -u * log2 u := by unfold negPLogP; rw [if_neg (not_le.mpr hu_pos)]
        rw [hnu]; ring
      -- Bound shannonEntropy P_J ≤ E[J + 1] ≤ 2 using tree_shannonEntropy_le_unary_expect + halving decay
      have hPJ_le2 : shannonEntropy P_J ≤ 2 := by
        refine le_trans (tree_shannonEntropy_le_unary_expect P_J) ?_
        -- E[J + 1] = ∑_{j=0}^{L-1} Pr(J ≥ j) = (1/u) ∑_{j=0}^{L-1} P(remainingSet j) ≤ ∑_{j=0}^{L-1} (1/2)^j ≤ 2
        have htail : (∑ j : Fin cs.length, P_J.pmf j * ((j.1 + 1 : ℕ) : ℝ)) =
            (∑ t ∈ Finset.range cs.length, ∑ j : Fin cs.length, if t ≤ j.1 then P_J.pmf j else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
          congr 1
          have hcard : ((Finset.range cs.length).filter (fun t => t ≤ j.1)).card = j.1 + 1 := by
            have heq : (Finset.range cs.length).filter (fun t => t ≤ j.1) = Finset.range (j.1 + 1) := by
              ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
            rw [heq, Finset.card_range]
          rw [hcard]
        rw [htail]
        have htail_le : ∀ t ∈ Finset.range cs.length,
            (∑ j : Fin cs.length, if t ≤ j.1 then P_J.pmf j else 0) ≤ (1 / 2 : ℝ) ^ t := by
          intro t ht
          have ht_lt : t < cs.length := Finset.mem_range.mp ht
          -- ∑_{j ≥ t} checkHitMass j ≤ ∑_{e ∈ remainingSet (nonzeroSupport P) cs t} P.pmf e ≤ (1/2)^t * u
          have hmass_le : (∑ j : Fin cs.length, if t ≤ j.1 then checkHitMass P cs j else 0) ≤
              ∑ e ∈ remainingSet (nonzeroSupport P) cs t, P.pmf e := by
            -- Each e hit at some j ≥ t must be nonzero with P.pmf e > 0 and survive all i < t,
            -- and each e is hit at most once!
            unfold checkHitMass
            have hite : ∀ j : Fin cs.length,
                (if t ≤ j.1 then ∑ e : Fin m → Bool,
                  if (∀ i : Fin j.1, dotF2 (cs.get ⟨i.1, lt_trans i.2 j.2⟩) e = false) ∧
                     dotF2 (cs.get j) e = true then P.pmf e else 0 else 0) =
                ∑ e : Fin m → Bool,
                  if t ≤ j.1 ∧ (∀ i : Fin j.1, dotF2 (cs.get ⟨i.1, lt_trans i.2 j.2⟩) e = false) ∧
                     dotF2 (cs.get j) e = true then P.pmf e else 0 := by
              intro j; by_cases h : t ≤ j.1 <;> simp [h]
            simp_rw [hite]
            have hrem_sum : (∑ e ∈ remainingSet (nonzeroSupport P) cs t, P.pmf e) =
                ∑ e : Fin m → Bool,
                  if e ∈ nonzeroSupport P ∧
                     ∀ (i : ℕ) (_hij : i < t) (hil : i < cs.length), dotF2 (cs.get ⟨i, hil⟩) e = false
                  then P.pmf e else 0 := by
              rw [← Finset.sum_filter]
              congr 1; unfold remainingSet; ext e; simp
            rw [Finset.sum_comm, hrem_sum]
            refine Finset.sum_le_sum fun e _ => ?_
            by_cases hex : ∃ j : Fin cs.length,
                t ≤ j.1 ∧ (∀ i : Fin j.1, dotF2 (cs.get ⟨i.1, lt_trans i.2 j.2⟩) e = false) ∧
                dotF2 (cs.get j) e = true
            · obtain ⟨j₀, hj₀t, hj₀all, hj₀hit⟩ := hex
              rw [Finset.sum_eq_single j₀]
              · rw [if_pos ⟨hj₀t, hj₀all, hj₀hit⟩]
                by_cases hpos : 0 < P.pmf e
                · have hne : e ≠ fun _ => false := by
                    intro h0; rw [h0, dotF2_zero_right] at hj₀hit; cases hj₀hit
                  have hmem : e ∈ nonzeroSupport P := Finset.mem_filter.mpr ⟨Finset.mem_univ e, hne, hpos⟩
                  have hrem : ∀ (i : ℕ) (_hij : i < t) (hil : i < cs.length),
                      dotF2 (cs.get ⟨i, hil⟩) e = false := by
                    intro i hij _
                    exact hj₀all ⟨i, lt_of_lt_of_le hij hj₀t⟩
                  rw [if_pos ⟨hmem, hrem⟩]
                · have h0 : P.pmf e = 0 := le_antisymm (not_lt.mp hpos) (P.nonneg e)
                  simp [h0]
              · intro j _ hne
                have hnot : ¬ (t ≤ j.1 ∧ (∀ i : Fin j.1, dotF2 (cs.get ⟨i.1, lt_trans i.2 j.2⟩) e = false) ∧
                    dotF2 (cs.get j) e = true) := by
                  rintro ⟨_, hjall, hjhit⟩
                  rcases lt_trichotomy j.1 j₀.1 with hlt | heq | hgt
                  · have := hj₀all ⟨j.1, hlt⟩; rw [hjhit] at this; cases this
                  · exact hne (Fin.ext heq)
                  · have := hjall ⟨j₀.1, hgt⟩; rw [hj₀hit] at this; cases this
                rw [if_neg hnot]
              · intro h; exact absurd (Finset.mem_univ _) h
            · have h0 : (∑ j : Fin cs.length,
                  if t ≤ j.1 ∧ (∀ i : Fin j.1, dotF2 (cs.get ⟨i.1, lt_trans i.2 j.2⟩) e = false) ∧
                     dotF2 (cs.get j) e = true then P.pmf e else 0) = 0 :=
                Finset.sum_eq_zero fun j _ => if_neg (fun h => hex ⟨j, h⟩)
              rw [h0]
              split_ifs; exact P.nonneg e; exact le_rfl
          have hdecay := buildHalvingChecks_mass_decay P (nonzeroSupport P)
            (fun e he => (Finset.mem_filter.mp he).2) t
          rw [← nonzeroMass_eq_sum_support P] at hdecay
          have hdiv : (∑ j : Fin cs.length, if t ≤ j.1 then P_J.pmf j else 0) =
              (∑ j : Fin cs.length, if t ≤ j.1 then checkHitMass P cs j else 0) / u := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp [P_J]
          rw [hdiv, div_le_iff₀ hu_pos]
          exact le_trans hmass_le hdecay
        have hgeom : ∑ t ∈ Finset.range cs.length, (1 / 2 : ℝ) ^ t ≤ 2 := by
          have hg : ∀ N : ℕ, ∑ t ∈ Finset.range N, (1 / 2 : ℝ) ^ t = 2 - 2 * (1 / 2 : ℝ) ^ N := by
            intro N
            induction N with
            | zero => simp
            | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
          rw [hg cs.length]
          have : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ cs.length := by positivity
          linarith
        exact le_trans (Finset.sum_le_sum htail_le) hgeom
      rw [hsplit_u]
      unfold binaryEntropy
      nlinarith
  have hmono : binaryEntropy u + 2 * u ≤ binaryEntropy d + 2 * d := by
    have hh := binaryEntropy_mono_Icc ⟨hu0, by linarith⟩ ⟨by linarith, by linarith⟩ hu
    linarith
  rw [htele, hsurv_end] at hsum_le_surv
  linarith

/-! ### Part 3: Finite-Depth Ideal Tree `T_{m, K}` and Total Entropy Cost (eq. (10)) -/

/-- A node in the finite-depth alternating-reserve tree `T_{m, K}` carries:
    - `P_v`: conditional noise law of the current tester (`u_v = P_v(E ≠ 0) ≤ d`)
    - `Q_v`: conditional noise law of the current simulator's reserve (`Q_v(E ≠ 0) ≤ d`)
    - `r_v`: exact conditional probability of the simulator's reserve (`1/2 ≤ r_v ≤ 1`)
    - `a_v`: identity of the current tester (`Bool`). -/
structure IdealTreeNode (m : ℕ) (d : ℝ) where
  Pv : ProbDist (Fin m → Bool)
  Qv : ProbDist (Fin m → Bool)
  rv : ℝ
  av : Bool
  hPv : nonzeroMass Pv ≤ d
  hQv : nonzeroMass Qv ≤ d
  hrv_ge : 1 / 2 ≤ rv
  hrv_le : rv ≤ 1

/-- Child conditional noise law `Q_{(v,j)} = P_v(· | ∀ i ≤ j, ⟨c_i, E⟩ = 0)`. -/
noncomputable def childReserveDist {m : ℕ} {d : ℝ} (hd : d ≤ 1 / 4)
    (v : IdealTreeNode m d) (j : Fin (halvingCheckList v.Pv).length) :
    ProbDist (Fin m → Bool) :=
  let cs := halvingCheckList v.Pv
  let s := checkSurvProb v.Pv cs (j.1 + 1)
  have hs_pos : 0 < s := by
    have := checkSurvProb_ge_zero_mass v.Pv cs (j.1 + 1)
    linarith [v.hPv]
  { pmf := fun e =>
      if ∀ (i : ℕ) (_hij : i < j.1 + 1) (hil : i < cs.length),
        dotF2 (cs.get ⟨i, hil⟩) e = false
      then v.Pv.pmf e / s else 0
    nonneg := fun e => by split_ifs; exact div_nonneg (v.Pv.nonneg e) (le_of_lt hs_pos); exact le_rfl
    sum_one := by
      have hdiv : ∀ e, (if ∀ (i : ℕ) (_hij : i < j.1 + 1) (hil : i < cs.length),
          dotF2 (cs.get ⟨i, hil⟩) e = false
          then v.Pv.pmf e / s else 0) =
          (if ∀ (i : ℕ) (_hij : i < j.1 + 1) (hil : i < cs.length),
            dotF2 (cs.get ⟨i, hil⟩) e = false
          then v.Pv.pmf e else 0) / s := fun e => by split_ifs <;> simp
      simp_rw [hdiv, ← Finset.sum_div]
      exact div_self (ne_of_gt hs_pos) }

lemma childReserveDist_nonzeroMass_le {m : ℕ} {d : ℝ} (hd : d ≤ 1 / 4)
    (v : IdealTreeNode m d) (j : Fin (halvingCheckList v.Pv).length) :
    nonzeroMass (childReserveDist hd v j) ≤ d := by
  let cs := halvingCheckList v.Pv
  let s := checkSurvProb v.Pv cs (j.1 + 1)
  have hs_ge : 1 - nonzeroMass v.Pv ≤ s := checkSurvProb_ge_zero_mass v.Pv cs (j.1 + 1)
  have hs_pos : 0 < s := by linarith [v.hPv]
  have h0_eq : 1 - nonzeroMass v.Pv = v.Pv.pmf (fun _ => false) := by
    unfold nonzeroMass
    have hsum := v.Pv.sum_one
    rw [← Finset.add_sum_erase Finset.univ v.Pv.pmf (Finset.mem_univ (fun _ => false))] at hsum
    have hne : (∑ e : Fin m → Bool, if e ≠ (fun _ => false) then v.Pv.pmf e else 0) =
        ∑ e ∈ Finset.univ.erase (fun _ => false), v.Pv.pmf e := by
      rw [← Finset.sum_filter]; congr 1; ext e; simp
    linarith
  have h0_child : 1 - nonzeroMass (childReserveDist hd v j) = (childReserveDist hd v j).pmf (fun _ => false) := by
    unfold nonzeroMass
    have hsum := (childReserveDist hd v j).sum_one
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (fun _ => false))] at hsum
    have hne : (∑ e : Fin m → Bool, if e ≠ (fun _ => false) then (childReserveDist hd v j).pmf e else 0) =
        ∑ e ∈ Finset.univ.erase (fun _ => false), (childReserveDist hd v j).pmf e := by
      rw [← Finset.sum_filter]; congr 1; ext e; simp
    linarith
  have hchild0 : (childReserveDist hd v j).pmf (fun _ => false) = v.Pv.pmf (fun _ => false) / s := by
    unfold childReserveDist
    dsimp only
    rw [if_pos (fun _ _ _ => dotF2_zero_right _)]
  have hs_le1 : s ≤ 1 := by
    calc s ≤ ∑ e : Fin m → Bool, v.Pv.pmf e :=
          Finset.sum_le_sum fun e _ => by split_ifs; exact le_rfl; exact v.Pv.nonneg e
      _ = 1 := v.Pv.sum_one
  have hge : v.Pv.pmf (fun _ => false) ≤ v.Pv.pmf (fun _ => false) / s :=
    le_div_iff₀ hs_pos |>.mpr (mul_le_of_le_one_right (v.Pv.nonneg _) hs_le1)
  linarith [v.hPv]

/-- Child node `(v, j)` after stopping at check `j` (swapping tester and simulator roles). -/
noncomputable def childNode {m : ℕ} {d : ℝ} (hd : d ≤ 1 / 4)
    (v : IdealTreeNode m d) (j : Fin (halvingCheckList v.Pv).length) : IdealTreeNode m d where
  Pv := v.Qv
  Qv := childReserveDist hd v j
  rv := 1 / 2
  av := !v.av
  hPv := v.hQv
  hQv := childReserveDist_nonzeroMass_le hd v j
  hrv_ge := le_rfl
  hrv_le := by norm_num

/-- Public stopping probability at check `j` inside node `v`: `stopProb(v, j) = σ_{v,j} * 2 q_j`. -/
noncomputable def nodeStopProb {m : ℕ} {d : ℝ} (v : IdealTreeNode m d)
    (j : Fin (halvingCheckList v.Pv).length) : ℝ :=
  nodeSigma v.Pv (halvingCheckList v.Pv) j.1 * (2 * checkCondHitProb v.Pv (halvingCheckList v.Pv) j)

/-- Total stop probability `s_v = ∑_j stopProb(v, j) ≤ 2 d ≤ 1/2 ≤ r_v` (eq. (8)). -/
lemma node_total_stop_prob_le {m : ℕ} {d : ℝ} (hd : d ≤ 1 / 4) (v : IdealTreeNode m d) :
    ∑ j : Fin (halvingCheckList v.Pv).length, nodeStopProb v j ≤ 2 * d := by
  set cs := halvingCheckList v.Pv
  have hu4 : nonzeroMass v.Pv ≤ 1 / 4 := le_trans v.hPv hd
  -- Each term σ_j * 2 q_j ≤ checkSurvProb j * 2 q_j = 2 * checkHitMass j
  have hterm : ∀ j : Fin cs.length, nodeStopProb v j ≤ 2 * checkHitMass v.Pv cs j := by
    intro j
    unfold nodeStopProb
    have hsurv_pos : 0 < checkSurvProb v.Pv cs j.1 := by linarith [checkSurvProb_ge_zero_mass v.Pv cs j.1]
    have hq_nn : 0 ≤ checkCondHitProb v.Pv cs j := by
      unfold checkCondHitProb; split_ifs
      · exact le_rfl
      · exact div_nonneg (Finset.sum_nonneg fun e _ => by split_ifs; exact v.Pv.nonneg e; exact le_rfl)
          (Finset.sum_nonneg fun e _ => by split_ifs; exact v.Pv.nonneg e; exact le_rfl)
    -- nodeSigma ≤ checkSurvProb (proved identically as in node_check_entropy_le)
    have hsig_le : nodeSigma v.Pv cs j.1 ≤ checkSurvProb v.Pv cs j.1 := by
      -- Induction on k ≤ cs.length
      have hall : ∀ k ≤ cs.length, nodeSigma v.Pv cs k ≤ checkSurvProb v.Pv cs k := by
        intro k hk
        induction k with
        | zero =>
          simp only [nodeSigma, Nat.zero_min, Finset.range_zero, Finset.prod_empty]
          have h0 : checkSurvProb v.Pv cs 0 = 1 := by unfold checkSurvProb; simp [v.Pv.sum_one]
          rw [h0]
        | succ n ih =>
          have hn_lt : n < cs.length := Nat.lt_of_succ_le hk
          have hih := ih (le_of_lt hn_lt)
          have hsig_s : nodeSigma v.Pv cs (n + 1) =
              nodeSigma v.Pv cs n * (1 - 2 * checkCondHitProb v.Pv cs ⟨n, hn_lt⟩) := by
            unfold nodeSigma; rw [min_eq_left hk, min_eq_left (le_of_lt hn_lt), Finset.prod_range_succ, dif_pos hn_lt]
          have hsurv_s : checkSurvProb v.Pv cs (n + 1) =
              checkSurvProb v.Pv cs n * (1 - checkCondHitProb v.Pv cs ⟨n, hn_lt⟩) := by
            have hspos : 0 < checkSurvProb v.Pv cs n := by linarith [checkSurvProb_ge_zero_mass v.Pv cs n]
            unfold checkCondHitProb; rw [if_neg (ne_of_gt hspos)]
            have hsplit : checkSurvProb v.Pv cs (n + 1) + checkHitMass v.Pv cs ⟨n, hn_lt⟩ =
                checkSurvProb v.Pv cs n := by
              unfold checkSurvProb checkHitMass
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun e _ => ?_
              by_cases hall_e : ∀ i : Fin n, dotF2 (cs.get ⟨i.1, lt_trans i.2 hn_lt⟩) e = false
              · have hs0 : ∀ (i : ℕ) (_hij : i < n) (hil : i < cs.length),
                    dotF2 (cs.get ⟨i, hil⟩) e = false :=
                  fun i hij _ => hall_e ⟨i, hij⟩
                by_cases hj : dotF2 (cs.get ⟨n, hn_lt⟩) e = true
                · have hnot : ¬ ∀ (i : ℕ) (_hij : i < n + 1) (hil : i < cs.length),
                      dotF2 (cs.get ⟨i, hil⟩) e = false := by
                    intro h; have h' := h n (Nat.lt_succ_self n) hn_lt; rw [hj] at h'; cases h'
                  rw [if_neg hnot, if_pos ⟨hall_e, hj⟩, if_pos hs0, zero_add]
                · have hjf : dotF2 (cs.get ⟨n, hn_lt⟩) e = false := by cases h : dotF2 (cs.get ⟨n, hn_lt⟩) e <;> simp_all
                  have hs1 : ∀ (i : ℕ) (_hij : i < n + 1) (hil : i < cs.length),
                      dotF2 (cs.get ⟨i, hil⟩) e = false := by
                    intro i hij hil
                    by_cases hi : i < n
                    · exact hall_e ⟨i, hi⟩
                    · have hi_eq : i = n := by omega
                      have hfin : (⟨i, hil⟩ : Fin cs.length) = ⟨n, hn_lt⟩ := Fin.ext hi_eq
                      rw [hfin]; exact hjf
                  rw [if_pos hs1, if_neg (fun h => hj h.2), if_pos hs0, add_zero]
              · have hnot0 : ¬ ∀ (i : ℕ) (_hij : i < n) (hil : i < cs.length),
                    dotF2 (cs.get ⟨i, hil⟩) e = false :=
                  fun h => hall_e (fun i => h i.1 i.2 (lt_trans i.2 hn_lt))
                have hnot1 : ¬ ∀ (i : ℕ) (_hij : i < n + 1) (hil : i < cs.length),
                    dotF2 (cs.get ⟨i, hil⟩) e = false :=
                  fun h => hall_e (fun i => h i.1 (Nat.lt_succ_of_lt i.2) (lt_trans i.2 hn_lt))
                rw [if_neg hnot1, if_neg (fun h => hall_e h.1), if_neg hnot0, add_zero]
            field_simp [ne_of_gt hspos]; linarith
          rw [hsig_s, hsurv_s]
          have hq_nn' : 0 ≤ checkCondHitProb v.Pv cs ⟨n, hn_lt⟩ := by
            unfold checkCondHitProb; split_ifs
            · exact le_rfl
            · exact div_nonneg (Finset.sum_nonneg fun e _ => by split_ifs; exact v.Pv.nonneg e; exact le_rfl)
                (Finset.sum_nonneg fun e _ => by split_ifs; exact v.Pv.nonneg e; exact le_rfl)
          have hq_le' : checkCondHitProb v.Pv cs ⟨n, hn_lt⟩ ≤ 1 / 4 :=
            le_trans (checkCondHitProb_le_nonzeroMass v.Pv cs ⟨n, hn_lt⟩ hu4) hu4
          have hsig_nn : 0 ≤ nodeSigma v.Pv cs n := by
            unfold nodeSigma
            refine Finset.prod_nonneg fun i hi => ?_
            split_ifs with hlt
            · linarith [checkCondHitProb_le_nonzeroMass v.Pv cs ⟨i, hlt⟩ hu4]
            · exact zero_le_one
          nlinarith
      exact hall j.1 (le_of_lt j.2)
    have hmul := mul_le_mul_of_nonneg_right hsig_le (by linarith : 0 ≤ 2 * checkCondHitProb v.Pv cs j)
    have heq : checkSurvProb v.Pv cs j.1 * (2 * checkCondHitProb v.Pv cs j) = 2 * checkHitMass v.Pv cs j := by
      unfold checkCondHitProb; rw [if_neg (ne_of_gt hsurv_pos)]
      field_simp [ne_of_gt hsurv_pos]
    linarith
  -- ∑_j checkHitMass j ≤ nonzeroMass v.Pv ≤ d
  have hsum_hit_le : ∑ j : Fin cs.length, checkHitMass v.Pv cs j ≤ nonzeroMass v.Pv := by
    unfold checkHitMass nonzeroMass
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun e _ => ?_
    by_cases hex : ∃ j : Fin cs.length,
        (∀ i : Fin j.1, dotF2 (cs.get ⟨i.1, lt_trans i.2 j.2⟩) e = false) ∧ dotF2 (cs.get j) e = true
    · obtain ⟨j₀, hj₀all, hj₀hit⟩ := hex
      rw [Finset.sum_eq_single j₀]
      · have hne : e ≠ fun _ => false := fun h0 => by rw [h0, dotF2_zero_right] at hj₀hit; cases hj₀hit
        rw [if_pos ⟨hj₀all, hj₀hit⟩, if_pos hne]
      · intro j _ hne
        have hnot : ¬ ((∀ i : Fin j.1, dotF2 (cs.get ⟨i.1, lt_trans i.2 j.2⟩) e = false) ∧ dotF2 (cs.get j) e = true) := by
          rintro ⟨hjall, hjhit⟩
          rcases lt_trichotomy j.1 j₀.1 with hlt | heq | hgt
          · have := hj₀all ⟨j.1, hlt⟩; rw [hjhit] at this; cases this
          · exact hne (Fin.ext heq)
          · have := hjall ⟨j₀.1, hgt⟩; rw [hj₀hit] at this; cases this
        rw [if_neg hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero fun j _ => if_neg (fun h => hex ⟨j, h⟩)]
      split_ifs; exact v.Pv.nonneg e; exact le_rfl
  calc ∑ j : Fin cs.length, nodeStopProb v j
      ≤ ∑ j : Fin cs.length, 2 * checkHitMass v.Pv cs j := Finset.sum_le_sum fun j _ => hterm j
    _ = 2 * ∑ j : Fin cs.length, checkHitMass v.Pv cs j := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * nonzeroMass v.Pv := by linarith
    _ ≤ 2 * d := by linarith [v.hPv]

/-- Recursive drop probability of `IdealTreeNode` over remaining depth `K`. -/
noncomputable def treeDropProb {m : ℕ} {d : ℝ} (hd : d ≤ 1 / 4) :
    (K : ℕ) → IdealTreeNode m d → ℝ
  | 0, _ => 1
  | K + 1, v => ∑ j : Fin (halvingCheckList v.Pv).length,
      nodeStopProb v j * treeDropProb hd K (childNode hd v j)

/-- Recursive total ideal check entropy cost of `IdealTreeNode` over remaining depth `K`. -/
noncomputable def treeEntropyCost {m : ℕ} {d : ℝ} (hd : d ≤ 1 / 4) :
    (K : ℕ) → IdealTreeNode m d → ℝ
  | 0, _ => 0
  | K + 1, v =>
    (∑ j : Fin (halvingCheckList v.Pv).length,
      nodeSigma v.Pv (halvingCheckList v.Pv) j.1 *
        binaryEntropy (checkCondHitProb v.Pv (halvingCheckList v.Pv) j)) +
    ∑ j : Fin (halvingCheckList v.Pv).length,
      nodeStopProb v j * treeEntropyCost hd K (childNode hd v j)

lemma nodeStopProb_nonneg {m : ℕ} {d : ℝ} (hd : d ≤ 1 / 4) (v : IdealTreeNode m d)
    (j : Fin (halvingCheckList v.Pv).length) : 0 ≤ nodeStopProb v j := by
  unfold nodeStopProb
  have hu4 : nonzeroMass v.Pv ≤ 1 / 4 := le_trans v.hPv hd
  have hsig_nn : 0 ≤ nodeSigma v.Pv (halvingCheckList v.Pv) j.1 := by
    unfold nodeSigma
    refine Finset.prod_nonneg fun i _ => ?_
    split_ifs with hlt
    · linarith [checkCondHitProb_le_nonzeroMass v.Pv (halvingCheckList v.Pv) ⟨i, hlt⟩ hu4]
    · exact zero_le_one
  have hq_nn : 0 ≤ checkCondHitProb v.Pv (halvingCheckList v.Pv) j := by
    unfold checkCondHitProb; split_ifs
    · exact le_rfl
    · exact div_nonneg (Finset.sum_nonneg fun e _ => by split_ifs; exact v.Pv.nonneg e; exact le_rfl)
        (Finset.sum_nonneg fun e _ => by split_ifs; exact v.Pv.nonneg e; exact le_rfl)
  positivity

/-- **Drop probability bound**: `treeDropProb K v ≤ (2 d)^K`. -/
theorem treeDropProb_le {m : ℕ} {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1 / 4) :
    ∀ (K : ℕ) (v : IdealTreeNode m d), treeDropProb hd K v ≤ (2 * d) ^ K
  | 0, _ => by simp [treeDropProb]
  | K + 1, v => by
    unfold treeDropProb
    calc ∑ j : Fin (halvingCheckList v.Pv).length,
          nodeStopProb v j * treeDropProb hd K (childNode hd v j)
        ≤ ∑ j : Fin (halvingCheckList v.Pv).length, nodeStopProb v j * (2 * d) ^ K :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (treeDropProb_le hd0 hd K (childNode hd v j))
              (nodeStopProb_nonneg hd v j)
      _ = (∑ j : Fin (halvingCheckList v.Pv).length, nodeStopProb v j) * (2 * d) ^ K :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (2 * d) * (2 * d) ^ K :=
          mul_le_mul_of_nonneg_right (node_total_stop_prob_le hd v) (by positivity)
      _ = (2 * d) ^ (K + 1) := by rw [pow_succ']

/-- **Total ideal check entropy bound (eq. (10))**:
    `treeEntropyCost K v ≤ (h(d) + 2 d) / (1 - 2 d)`. -/
theorem treeEntropyCost_le {m : ℕ} {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1 / 4) :
    ∀ (K : ℕ) (v : IdealTreeNode m d),
      treeEntropyCost hd K v ≤ (binaryEntropy d + 2 * d) / (1 - 2 * d)
  | 0, _ => by
    unfold treeEntropyCost
    exact div_nonneg (add_nonneg (binaryEntropy_nonneg d hd0 (by linarith)) (by linarith)) (by linarith)
  | K + 1, v => by
    unfold treeEntropyCost
    have h1 := node_check_entropy_le v.Pv hd v.hPv
    have h2 : ∑ j : Fin (halvingCheckList v.Pv).length,
        nodeStopProb v j * treeEntropyCost hd K (childNode hd v j) ≤
      (2 * d) * ((binaryEntropy d + 2 * d) / (1 - 2 * d)) := by
      calc _ ≤ ∑ j : Fin (halvingCheckList v.Pv).length,
            nodeStopProb v j * ((binaryEntropy d + 2 * d) / (1 - 2 * d)) :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (treeEntropyCost_le hd0 hd K (childNode hd v j))
                (nodeStopProb_nonneg hd v j)
        _ = (∑ j : Fin (halvingCheckList v.Pv).length, nodeStopProb v j) *
              ((binaryEntropy d + 2 * d) / (1 - 2 * d)) := (Finset.sum_mul _ _ _).symm
        _ ≤ (2 * d) * ((binaryEntropy d + 2 * d) / (1 - 2 * d)) :=
            mul_le_mul_of_nonneg_right (node_total_stop_prob_le hd v)
              (div_nonneg (add_nonneg (binaryEntropy_nonneg d hd0 (by linarith)) (by linarith)) (by linarith))
    have halg : (binaryEntropy d + 2 * d) + (2 * d) * ((binaryEntropy d + 2 * d) / (1 - 2 * d)) =
        (binaryEntropy d + 2 * d) / (1 - 2 * d) := by
      field_simp [ne_of_gt (by linarith : 0 < 1 - 2 * d)]; ring
    linarith

end InfoTheory.PaperProofs.ObliviousTransferCapacityBsc
