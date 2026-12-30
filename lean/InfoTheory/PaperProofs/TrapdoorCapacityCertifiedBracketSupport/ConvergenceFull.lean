import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.ConvergenceDiv

/-!
# Flag-Run Decomposition, Divergence Bound (`eq:div_bound`), and Full Support (Theorem 1(c))

This module combines `FlagPerturbation`, `DivBound`, and `ConvergenceDiv` to prove:
- `thm_div_bound`: for any stationary capacity-achieving `P : StationaryJointProcess`,
  `n ≥ 1`, and test law `νPi : ProbDist (Bool × (Fin n → Bool))`,
  `AbsCont VPi (P.outDist n) ∧ klDivergence VPi (P.outDist n) ≤ n * C_TD - F_block νPi + 10`,
  where `VPi = Q_nu ((P.nu 0).fst.prod νPi.snd)`.
- `thm_convergence_c_full_support`: `0 < (P.outDist n).pmf y` for all `n ≥ 1` and `y`.
-/

open scoped BigOperators
open InfoTheory

namespace InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket

/-! ### 1. Flag-Run Decomposition `flagBlocks` and Joining Lower Bound -/

lemma probDist_map_comp {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist α) (f : α → β) (g : β → γ) :
    (P.map f).map g = P.map (g ∘ f) := by
  classical
  apply probDist_ext; intro c
  unfold ProbDist.map; dsimp only
  trans (∑ b : β, ∑ a : α, if g b = c then if f a = b then P.pmf a else 0 else 0)
  · refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : g b = c <;> simp [h]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (f a)]
    · simp
    · intro b _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Decompose a list of cell flags `bs : List Bool` (with `acc` pending unmarked `false` cells)
into alternating maximal unmarked runs `P.nu (L * n)` and marked cells `νPi`. -/
def flagBlocksAux (n : ℕ) (P : StationaryJointProcess)
    (νPi : ProbDist (Bool × (Fin n → Bool))) :
    List Bool → ℕ → List (Σ k : ℕ, ProbDist (Bool × (Fin k → Bool)))
  | [], 0 => []
  | [], acc + 1 => [⟨(acc + 1) * n, P.nu ((acc + 1) * n)⟩]
  | false :: rest, acc => flagBlocksAux n P νPi rest (acc + 1)
  | true :: rest, 0 => ⟨n, νPi⟩ :: flagBlocksAux n P νPi rest 0
  | true :: rest, acc + 1 =>
      ⟨(acc + 1) * n, P.nu ((acc + 1) * n)⟩ :: ⟨n, νPi⟩ :: flagBlocksAux n P νPi rest 0

/-- Total length of `flagBlocksAux n P νPi bs acc` is `(bs.length + acc) * n`. -/
lemma flagBlocksAux_sum_len (n : ℕ) (P : StationaryJointProcess)
    (νPi : ProbDist (Bool × (Fin n → Bool))) (bs : List Bool) (acc : ℕ) :
    ((flagBlocksAux n P νPi bs acc).map Sigma.fst).sum = (bs.length + acc) * n := by
  induction bs generalizing acc with
  | nil =>
    cases acc with
    | zero => simp [flagBlocksAux]
    | succ a => simp [flagBlocksAux]
  | cons b rest ih =>
    cases b with
    | false =>
      simp only [flagBlocksAux, List.length_cons]
      rw [ih (acc + 1)]; ring
    | true =>
      cases acc with
      | zero =>
        simp only [flagBlocksAux, List.map_cons, List.sum_cons, List.length_cons]
        rw [ih 0]; ring
      | succ a =>
        simp only [flagBlocksAux, List.map_cons, List.sum_cons, List.length_cons]
        rw [ih 0]; ring

/-- Joining lower bound for `flagBlocksAux` when `P.statRate = C_TD` and `1 ≤ n`. -/
lemma flagBlocksAux_joining_lb {n : ℕ} (hn : 1 ≤ n) (P : StationaryJointProcess)
    (hopt : P.statRate = C_TD) (νPi : ProbDist (Bool × (Fin n → Bool)))
    (bs : List Bool) (acc : ℕ) :
    ((flagBlocksAux n P νPi bs acc).map fun p => F_block p.2 - 5).sum ≥
      (((bs.length + acc - bs.count true : ℕ) : ℝ) * (n : ℝ) * C_TD -
        5 * ((bs.count true : ℝ) + 1) +
        (bs.count true : ℝ) * (F_block νPi - 5)) := by
  have hcount_le : bs.count true ≤ bs.length := List.count_le_length
  induction bs generalizing acc with
  | nil =>
    cases acc with
    | zero =>
      simp only [flagBlocksAux, List.map_nil, List.sum_nil, List.length_nil, List.count_nil,
        Nat.add_zero, Nat.sub_zero, Nat.cast_zero, zero_mul, zero_add, ge_iff_le]
      linarith
    | succ a =>
      simp only [flagBlocksAux, List.map_singleton, List.sum_singleton, List.length_nil,
        List.count_nil, Nat.zero_add, Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero, ge_iff_le]
      have hF := P.F_block_ge_of_opt hopt (show 1 ≤ (a + 1) * n by nlinarith)
      push_cast at hF ⊢
      linarith
  | cons b rest ih =>
    have hcr : rest.count true ≤ rest.length := List.count_le_length
    cases b with
    | false =>
      simp only [flagBlocksAux, List.length_cons, List.count_cons_of_ne (by decide : false ≠ true)]
      have hih := ih (acc + 1) hcr
      have heq : rest.length + (acc + 1) - rest.count true = rest.length + 1 + acc - rest.count true := by omega
      rw [heq] at hih
      exact hih
    | true =>
      cases acc with
      | zero =>
        simp only [flagBlocksAux, List.map_cons, List.sum_cons, List.length_cons, List.count_cons_self]
        have hih := ih 0 hcr
        have hsub : rest.length + 1 + 0 - (rest.count true + 1) = rest.length + 0 - rest.count true := by omega
        rw [hsub]
        push_cast at hih ⊢
        linarith
      | succ a =>
        simp only [flagBlocksAux, List.map_cons, List.sum_cons, List.length_cons, List.count_cons_self]
        have hih := ih 0 hcr
        have hF := P.F_block_ge_of_opt hopt (show 1 ≤ (a + 1) * n by nlinarith)
        have hsub : rest.length + 1 + (a + 1) - (rest.count true + 1) =
            (rest.length + 0 - rest.count true) + (a + 1) := by omega
        rw [hsub]
        push_cast at hF hih ⊢
        linarith

/-- Splitting `flagBlocksAux` at a `true` flag: `flagBlocksAux (bs₁ ++ [true] ++ bs₂) acc`
equals `flagBlocksAux (bs₁ ++ [true]) acc ++ flagBlocksAux bs₂ 0`. -/
lemma flagBlocksAux_split_after_true (n : ℕ) (P : StationaryJointProcess)
    (νPi : ProbDist (Bool × (Fin n → Bool))) (bs₁ bs₂ : List Bool) (acc : ℕ) :
    flagBlocksAux n P νPi (bs₁ ++ true :: bs₂) acc =
      flagBlocksAux n P νPi (bs₁ ++ [true]) acc ++ flagBlocksAux n P νPi bs₂ 0 := by
  induction bs₁ generalizing acc with
  | nil =>
    cases acc with
    | zero => simp [flagBlocksAux]
    | succ a => simp [flagBlocksAux]
  | cons b rest ih =>
    cases b with
    | false =>
      simp only [List.cons_append, flagBlocksAux]
      exact ih (acc + 1)
    | true =>
      cases acc with
      | zero =>
        simp only [List.cons_append, flagBlocksAux]
        rw [ih 0]
      | succ a =>
        simp only [List.cons_append, flagBlocksAux]
        rw [ih 0]

/-- `flagBlocksAux` on a pure `false` run followed by `true :: bs₂` or `[]`. -/
lemma flagBlocksAux_replicate_false (n : ℕ) (P : StationaryJointProcess)
    (νPi : ProbDist (Bool × (Fin n → Bool))) (L : ℕ) (bs₂ : List Bool) (acc : ℕ) :
    flagBlocksAux n P νPi (List.replicate L false ++ bs₂) acc =
      flagBlocksAux n P νPi bs₂ (acc + L) := by
  induction L generalizing acc with
  | zero => simp
  | succ L ih =>
    simp only [List.replicate_succ, List.cons_append, flagBlocksAux]
    rw [ih (acc + 1), show acc + 1 + L = acc + (L + 1) by omega]

/-- For a flag vector `e : Fin N → Bool`, the list of alternating unmarked runs and marked cells. -/
def flagBlocks {N : ℕ} (n : ℕ) (P : StationaryJointProcess)
    (νPi : ProbDist (Bool × (Fin n → Bool))) (e : Fin N → Bool) :
    List (Σ k : ℕ, ProbDist (Bool × (Fin k → Bool))) :=
  flagBlocksAux n P νPi (List.ofFn e) 0

lemma flagBlocks_sum_len {N : ℕ} (n : ℕ) (P : StationaryJointProcess)
    (νPi : ProbDist (Bool × (Fin n → Bool))) (e : Fin N → Bool) :
    ((flagBlocks n P νPi e).map Sigma.fst).sum = N * n := by
  unfold flagBlocks
  rw [flagBlocksAux_sum_len, List.length_ofFn, Nat.add_zero]

/-- Explicit length-`N * n` input distribution given flag vector `e : Fin N → Bool`. -/
noncomputable def flagInputDist {N : ℕ} (n : ℕ) (P : StationaryJointProcess)
    (νPi : ProbDist (Bool × (Fin n → Bool))) (e : Fin N → Bool) :
    ProbDist (Fin (N * n) → Bool) :=
  reindexDist
    (by
      rw [List.map_map]
      exact flagBlocks_sum_len n P νPi e)
    (concatInputList ((flagBlocks n P νPi e).map fun p => (⟨p.1, p.2.snd⟩ : Σ k : ℕ, ProbDist (Fin k → Bool))))

lemma flagInputDist_joining_lb {N n : ℕ} (hn : 1 ≤ n) (P : StationaryJointProcess)
    (hopt : P.statRate = C_TD) (νPi : ProbDist (Bool × (Fin n → Bool))) (e : Fin N → Bool) :
    let N1 := (List.ofFn e).count true
    mutualInfo (channelJointDist false (flagInputDist n P νPi e)) ≥
      (((N - N1 : ℕ) : ℝ) * (n : ℝ) * C_TD - 5 * ((N1 : ℝ) + 1) + (N1 : ℝ) * (F_block νPi - 5)) := by
  intro N1
  unfold flagInputDist
  rw [mutualInfo_channelJointDist_reindex]
  have h1 := concatInputList_joining false (flagBlocks n P νPi e)
  have h2 := flagBlocksAux_joining_lb hn P hopt νPi (List.ofFn e) 0
  rw [List.length_ofFn, Nat.add_zero] at h2
  exact le_trans h2 h1

/-! ### 2. Lookback Slice Marginal of `flagInputDist` -/

/-- Helper: slice of `reindexDist h P` at offset `k` of length `m`. -/
lemma reindexDist_map_vecSlice {a b k m : ℕ} (hab : a = b) (hk : k + m ≤ b)
    (P : ProbDist (Fin a → Bool)) :
    (reindexDist hab P).map (fun x => vecSlice x k hk) =
      P.map (fun x => vecSlice x k (by omega : k + m ≤ a)) := by
  subst hab; rw [reindexDist_rfl]

/-- Helper: slice of `concatInputList (ls₁ ++ ls₂ ++ ls₃)` on the middle list `ls₂`. -/
lemma concatInputList_slice_middle (ls₁ ls₂ ls₃ : List (Σ k : ℕ, ProbDist (Fin k → Bool))) :
    let k₁ := (ls₁.map Sigma.fst).sum
    let k₂ := (ls₂.map Sigma.fst).sum
    let M := ((ls₁ ++ ls₂ ++ ls₃).map Sigma.fst).sum
    (concatInputList (ls₁ ++ ls₂ ++ ls₃)).map
        (fun x => vecSlice (k := k₂) x k₁ (by simp [k₁, k₂, M])) =
      concatInputList ls₂ := by
  intro k₁ k₂ M
  have h1 := concatInputList_append (ls₁ ++ ls₂) ls₃
  have h2 := concatInputList_append ls₁ ls₂
  rw [h1, reindexDist_map_vecSlice]
  -- Slice `[k₁, k₁ + k₂)` inside `concatDist (concatInputList (ls₁ ++ ls₂)) (concatInputList ls₃)`
  have hleft : (concatDist (concatInputList (ls₁ ++ ls₂)) (concatInputList ls₃)).map
      (fun x => vecSlice (k := k₂) x k₁ (by simp [k₁, k₂])) =
      (concatInputList (ls₁ ++ ls₂)).map (fun x => vecSlice (k := k₂) x k₁ (by simp [k₁, k₂])) := by
    have hcomp : (fun x : Fin (((ls₁ ++ ls₂).map Sigma.fst).sum + (ls₃.map Sigma.fst).sum) → Bool =>
        vecSlice (k := k₂) x k₁ (by simp [k₁, k₂])) =
        (fun x₁ : Fin ((ls₁ ++ ls₂).map Sigma.fst).sum → Bool => vecSlice (k := k₂) x₁ k₁ (by simp [k₁, k₂])) ∘
        (fun x => vecPrefix x (Nat.le_add_right _ _)) := by
      funext x i; rfl
    rw [hcomp, ← probDist_map_comp, concatDist_map_left]
  rw [hleft, h2, reindexDist_map_vecSlice]
  exact concatDist_map_right (concatInputList ls₁) (concatInputList ls₂)

/-- Lookback slice marginal of `flagInputDist` at cell `j` when cells `j - b, ..., j - 1` are unmarked. -/
lemma flagInputDist_lookback_slice {N n b : ℕ} (hb1 : 1 ≤ b)
    (P : StationaryJointProcess) (νPi : ProbDist (Bool × (Fin n → Bool)))
    (e : Fin N → Bool) (j : Fin N) (hbj : b ≤ j.1)
    (hzeros : ∀ i : Fin b, e ⟨j.1 - b + i.1, by omega⟩ = false) :
    have hbound : (j.1 - b) * n + (b + 1) * n ≤ N * n := by
      have h1 : j.1 - b + (b + 1) ≤ N := by omega
      calc (j.1 - b) * n + (b + 1) * n = (j.1 - b + (b + 1)) * n := by ring
        _ ≤ N * n := Nat.mul_le_mul_right n h1
    (e j = false →
      (flagInputDist n P νPi e).map (fun x => vecSlice (k := (b + 1) * n) x ((j.1 - b) * n) hbound) =
      (P.nu ((b + 1) * n)).snd) ∧
    (e j = true →
      (flagInputDist n P νPi e).map (fun x => vecSlice (k := (b + 1) * n) x ((j.1 - b) * n) hbound) =
      reindexDist (by ring : b * n + n = (b + 1) * n) (concatDist (P.nu (b * n)).snd νPi.snd)) := by
  intro hbound
  classical
  have hl_ex : ∃ l : ℕ, l ≤ j.1 - b ∧
      (∀ t : Fin N, l ≤ t.1 → t.1 < j.1 → e t = false) ∧
      (l = 0 ∨ (1 ≤ l ∧ ∃ hlt : l - 1 < N, e ⟨l - 1, hlt⟩ = true)) := by
    suffices haux : ∀ k : ℕ, k ≤ j.1 - b →
        (∀ t : Fin N, k ≤ t.1 → t.1 < j.1 → e t = false) →
        ∃ l : ℕ, l ≤ k ∧ (∀ t : Fin N, l ≤ t.1 → t.1 < j.1 → e t = false) ∧
          (l = 0 ∨ (1 ≤ l ∧ ∃ hlt : l - 1 < N, e ⟨l - 1, hlt⟩ = true)) by
      exact haux (j.1 - b) le_rfl (fun t h1 h2 => by
        have hi : t.1 - (j.1 - b) < b := by omega
        have heq : t = ⟨j.1 - b + (t.1 - (j.1 - b)), by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [heq]; exact hzeros ⟨t.1 - (j.1 - b), hi⟩)
    intro k
    induction k with
    | zero => intro _ h; exact ⟨0, le_rfl, h, Or.inl rfl⟩
    | succ k ih =>
      intro hk hfalse
      cases hek : e ⟨k, by omega⟩
      · obtain ⟨l, hlk, h1, h2⟩ := ih (by omega) fun t h1 h2 => by
          by_cases htk : t.1 = k
          · have : t = ⟨k, by omega⟩ := Fin.ext htk; rw [this, hek]
          · exact hfalse t (by omega) h2
        exact ⟨l, by omega, h1, h2⟩
      · exact ⟨k + 1, le_rfl, hfalse, Or.inr ⟨by omega, ⟨by omega, hek⟩⟩⟩
  obtain ⟨l, hlj, hl_false, hl_prev⟩ := hl_ex
  -- Split `List.ofFn e = bs_pre ++ bs_mid ++ bs_suf`!
  have hlist_split : ∀ (r : ℕ) (hr : j.1 ≤ r) (hrN : r ≤ N)
      (hrun : ∀ t : Fin N, l ≤ t.1 → t.1 < r → e t = false),
      List.ofFn e =
        (List.ofFn e).take l ++ List.replicate (r - l) false ++ (List.ofFn e).drop r := by
    intro r hr hrN hrun
    apply List.ext_getElem
    · simp; omega
    · intro idx h1 h2
      simp only [List.length_append, List.length_take, List.length_ofFn, List.length_replicate,
        List.length_drop] at h1 h2
      by_cases hlt1 : idx < l
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_take]
      · by_cases hlt2 : idx < r
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega),
            List.getElem_replicate, List.getElem_ofFn]
          exact hrun ⟨idx, by omega⟩ (by dsimp only; omega) hlt2
        · rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
          simp only [List.length_append, List.length_take, List.length_ofFn, List.length_replicate]
          have hsub : r + (idx - (min l N + (r - l))) = idx := by omega
          simp [hsub]
  -- Helper: `flagBlocksAux` on `take l ++ bs₂` when `l = 0` or `e (l - 1) = true`!
  have hsplit_l : ∀ bs₂ : List Bool,
      flagBlocksAux n P νPi ((List.ofFn e).take l ++ bs₂) 0 =
        flagBlocksAux n P νPi ((List.ofFn e).take l) 0 ++ flagBlocksAux n P νPi bs₂ 0 := by
    intro bs₂
    rcases hl_prev with rfl | ⟨hl1, hlt, htrue⟩
    · simp [flagBlocksAux]
    · have htake : (List.ofFn e).take l = (List.ofFn e).take (l - 1) ++ [true] := by
        apply List.ext_getElem
        · simp; omega
        · intro idx h1 h2
          simp only [List.length_take, List.length_ofFn, List.length_append, List.length_singleton] at h1 h2
          by_cases h : idx < l - 1
          · rw [List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem_take]
          · have hidx : idx = l - 1 := by omega
            subst hidx
            rw [List.getElem_append_right (by simp)]
            simp [show l - 1 - min (l - 1) N = 0 by omega, htrue]
      rw [htake, List.append_assoc, List.singleton_append, flagBlocksAux_split_after_true]
  constructor
  · -- Case 1: `e j = false`
    intro hej
    -- Find maximal `r ≥ j.1 + 1` where `[l, r)` is all-`false` and `r = N ∨ e r = true`
    have hr_ex : ∃ r : ℕ, j.1 + 1 ≤ r ∧ r ≤ N ∧
        (∀ t : Fin N, l ≤ t.1 → t.1 < r → e t = false) ∧
        (r = N ∨ ∃ hlt : r < N, e ⟨r, hlt⟩ = true) := by
      suffices haux : ∀ d : ℕ, j.1 + 1 + d ≤ N →
          (∀ t : Fin N, l ≤ t.1 → t.1 < N - d → e t = false) →
          ∃ r : ℕ, N - d ≤ r ∧ r ≤ N ∧ (∀ t : Fin N, l ≤ t.1 → t.1 < r → e t = false) ∧
            (r = N ∨ ∃ hlt : r < N, e ⟨r, hlt⟩ = true) by
        -- Induction on `N - r` instead:
        obtain ⟨r, h1, h2, h3, h4⟩ := haux (N - (j.1 + 1)) (by omega) (fun t ht1 ht2 => by
          have ht' : t.1 ≤ j.1 := by omega
          by_cases htj : t.1 = j.1
          · have : t = j := Fin.ext htj; rw [this, hej]
          · exact hl_false t ht1 (by omega))
        exact ⟨r, by omega, h2, h3, h4⟩
      intro d
      induction d with
      | zero => intro _ h; exact ⟨N, by omega, le_rfl, h, Or.inl rfl⟩
      | succ d ih =>
        intro hd hfalse
        have hlt : N - (d + 1) < N := by omega
        cases her : e ⟨N - (d + 1), hlt⟩
        · obtain ⟨r, hr1, hr2, hr3, hr4⟩ := ih (by omega) (fun t h1 h2 => by
            by_cases hte : t.1 = N - (d + 1)
            · have : t = ⟨N - (d + 1), hlt⟩ := Fin.ext hte; rw [this, her]
            · exact hfalse t h1 (by omega))
          exact ⟨r, by omega, hr2, hr3, hr4⟩
        · exact ⟨N - (d + 1), le_rfl, by omega, hfalse, Or.inr ⟨hlt, her⟩⟩
    obtain ⟨r, hr_ge, hrN, hrun, hr_next⟩ := hr_ex
    have hL : 1 ≤ r - l := by omega
    have hblocks : flagBlocks n P νPi e =
        flagBlocksAux n P νPi ((List.ofFn e).take l) 0 ++
          [⟨(r - l) * n, P.nu ((r - l) * n)⟩] ++
          flagBlocksAux n P νPi ((List.ofFn e).drop r) 0 := by
      unfold flagBlocks
      conv_lhs => rw [hlist_split r (by omega) hrN hrun, List.append_assoc, hsplit_l,
        flagBlocksAux_replicate_false, Nat.zero_add]
      rw [List.append_assoc]
      congr 1
      rcases hr_next with hr_eq | ⟨hlt, htrue⟩
      · have hdrop : (List.ofFn e).drop r = [] := by rw [hr_eq]; simp
        rw [hdrop]
        obtain ⟨k, hk⟩ : ∃ k, r - l = k + 1 := ⟨r - l - 1, by omega⟩
        rw [hk]; simp [flagBlocksAux]
      · have hdrop : (List.ofFn e).drop r = true :: (List.ofFn e).drop (r + 1) := by
          rw [List.drop_eq_getElem_cons (by simp; omega), List.getElem_ofFn, htrue]
        rw [hdrop]
        obtain ⟨k, hk⟩ : ∃ k, r - l = k + 1 := ⟨r - l - 1, by omega⟩
        rw [hk]; simp [flagBlocksAux]
    -- Apply `concatInputList_slice_middle` + `P.nu_snd_slice`!
    unfold flagInputDist
    rw [reindexDist_map_vecSlice]
    let fMap : (Σ k : ℕ, ProbDist (Bool × (Fin k → Bool))) → (Σ k : ℕ, ProbDist (Fin k → Bool)) :=
      fun p => ⟨p.1, p.2.snd⟩
    have hmap_eq : (flagBlocks n P νPi e).map fMap =
        ((flagBlocksAux n P νPi ((List.ofFn e).take l) 0).map fMap) ++
          [⟨(r - l) * n, (P.nu ((r - l) * n)).snd⟩] ++
          ((flagBlocksAux n P νPi ((List.ofFn e).drop r) 0).map fMap) := by
      rw [hblocks]; simp [fMap]
    have hk1 : (((flagBlocksAux n P νPi ((List.ofFn e).take l) 0).map fMap).map Sigma.fst).sum = l * n := by
      rw [List.map_map]; change ((flagBlocksAux n P νPi ((List.ofFn e).take l) 0).map Sigma.fst).sum = l * n
      rw [flagBlocksAux_sum_len, List.length_take, List.length_ofFn, Nat.min_eq_left (by omega), Nat.add_zero]
    have hmid := concatInputList_slice_middle
      ((flagBlocksAux n P νPi ((List.ofFn e).take l) 0).map fMap)
      [⟨(r - l) * n, (P.nu ((r - l) * n)).snd⟩]
      ((flagBlocksAux n P νPi ((List.ofFn e).drop r) 0).map fMap)
    have hsingle : concatInputList [⟨(r - l) * n, (P.nu ((r - l) * n)).snd⟩] = (P.nu ((r - l) * n)).snd := by
      unfold concatInputList; exact concatDist_nil_right _
    rw [hsingle] at hmid
    have hlen' : (((flagBlocks n P νPi e).map fMap).map Sigma.fst).sum = N * n := by
      rw [List.map_map]; exact flagBlocks_sum_len n P νPi e
    -- Slice `[(j.1 - b) * n, (j.1 - b + b + 1) * n)` is a sub-slice of `[l * n, r * n)`!
    have hsub : (fun x : Fin (((flagBlocks n P νPi e).map fMap).map Sigma.fst).sum → Bool =>
        vecSlice (k := (b + 1) * n) x ((j.1 - b) * n) (by rw [hlen']; exact hbound)) =
        (fun x' : Fin ((r - l) * n) → Bool => vecSlice (k := (b + 1) * n) x' ((j.1 - b - l) * n) (by
          have h1 : j.1 - b - l + (b + 1) ≤ r - l := by omega
          calc (j.1 - b - l) * n + (b + 1) * n = (j.1 - b - l + (b + 1)) * n := by ring
            _ ≤ (r - l) * n := Nat.mul_le_mul_right n h1)) ∘
        (fun x => vecSlice (k := (r - l) * n) x (l * n) (by
          rw [hlen']
          have h1 : l + (r - l) ≤ N := by omega
          calc l * n + (r - l) * n = (l + (r - l)) * n := by ring
            _ ≤ N * n := Nat.mul_le_mul_right n h1)) := by
      funext x i; unfold vecSlice; congr 1; apply Fin.ext; dsimp only
      have : l * n + ((j.1 - b - l) * n + i.1) = (j.1 - b) * n + i.1 := by
        have h1 : l + (j.1 - b - l) = j.1 - b := by omega
        calc l * n + ((j.1 - b - l) * n + i.1) = (l + (j.1 - b - l)) * n + i.1 := by ring
          _ = (j.1 - b) * n + i.1 := by rw [h1]
      exact this.symm
    rw [hsub, ← probDist_map_comp]
    have hmid' : (concatInputList ((flagBlocks n P νPi e).map fMap)).map
        (fun x => vecSlice (k := (r - l) * n) x (l * n) (by
          rw [hlen']
          have h1 : l + (r - l) ≤ N := by omega
          calc l * n + (r - l) * n = (l + (r - l)) * n := by ring
            _ ≤ N * n := Nat.mul_le_mul_right n h1)) = (P.nu ((r - l) * n)).snd := by
      have hcast : ∀ {lsA lsB : List (Σ k : ℕ, ProbDist (Fin k → Bool))} (heq : lsA = lsB)
          {kA kB : ℕ} (hk : kA = kB)
          (hA : kA + (r - l) * n ≤ (lsA.map Sigma.fst).sum)
          (hB : kB + (r - l) * n ≤ (lsB.map Sigma.fst).sum),
          (concatInputList lsA).map (fun x => vecSlice x kA hA) =
          (concatInputList lsB).map (fun x => vecSlice x kB hB) := by
        intro lsA lsB heq kA kB hk hA hB; subst heq; subst hk; rfl
      rw [hcast hmap_eq hk1.symm _ (by simp)]
      exact hmid
    rw [hmid']
    exact P.nu_snd_slice _
  · -- Case 2: `e j = true`
    intro hej
    have hL : 1 ≤ j.1 - l := by omega
    have hblocks : flagBlocks n P νPi e =
        flagBlocksAux n P νPi ((List.ofFn e).take l) 0 ++
          [⟨(j.1 - l) * n, P.nu ((j.1 - l) * n)⟩, ⟨n, νPi⟩] ++
          flagBlocksAux n P νPi ((List.ofFn e).drop (j.1 + 1)) 0 := by
      unfold flagBlocks
      conv_lhs => rw [hlist_split j.1 le_rfl (le_of_lt j.2) hl_false, List.append_assoc, hsplit_l,
        flagBlocksAux_replicate_false, Nat.zero_add]
      have hdrop : (List.ofFn e).drop j.1 = true :: (List.ofFn e).drop (j.1 + 1) := by
        rw [List.drop_eq_getElem_cons (by simp), List.getElem_ofFn, hej]
      rw [hdrop, List.append_assoc]
      congr 1
      obtain ⟨k, hk⟩ : ∃ k, j.1 - l = k + 1 := ⟨j.1 - l - 1, by omega⟩
      rw [hk]; simp [flagBlocksAux]
    unfold flagInputDist
    rw [reindexDist_map_vecSlice]
    let fMap : (Σ k : ℕ, ProbDist (Bool × (Fin k → Bool))) → (Σ k : ℕ, ProbDist (Fin k → Bool)) :=
      fun p => ⟨p.1, p.2.snd⟩
    have hmap_eq : (flagBlocks n P νPi e).map fMap =
        ((flagBlocksAux n P νPi ((List.ofFn e).take l) 0).map fMap) ++
          [⟨(j.1 - l) * n, (P.nu ((j.1 - l) * n)).snd⟩, ⟨n, νPi.snd⟩] ++
          ((flagBlocksAux n P νPi ((List.ofFn e).drop (j.1 + 1)) 0).map fMap) := by
      rw [hblocks]; simp [fMap]
    have hk1 : (((flagBlocksAux n P νPi ((List.ofFn e).take l) 0).map fMap).map Sigma.fst).sum = l * n := by
      rw [List.map_map]; change ((flagBlocksAux n P νPi ((List.ofFn e).take l) 0).map Sigma.fst).sum = l * n
      rw [flagBlocksAux_sum_len, List.length_take, List.length_ofFn, Nat.min_eq_left (by omega), Nat.add_zero]
    have hmid := concatInputList_slice_middle
      ((flagBlocksAux n P νPi ((List.ofFn e).take l) 0).map fMap)
      [⟨(j.1 - l) * n, (P.nu ((j.1 - l) * n)).snd⟩, ⟨n, νPi.snd⟩]
      ((flagBlocksAux n P νPi ((List.ofFn e).drop (j.1 + 1)) 0).map fMap)
    have hpair : concatInputList [⟨(j.1 - l) * n, (P.nu ((j.1 - l) * n)).snd⟩, ⟨n, νPi.snd⟩] =
        concatDist (P.nu ((j.1 - l) * n)).snd νPi.snd := by
      have hs1 : concatInputList [⟨n, νPi.snd⟩] = νPi.snd := concatDist_nil_right νPi.snd
      change concatDist (P.nu ((j.1 - l) * n)).snd (concatInputList [⟨n, νPi.snd⟩]) = _
      rw [hs1]; rfl
    have hlen' : (((flagBlocks n P νPi e).map fMap).map Sigma.fst).sum = N * n := by
      rw [List.map_map]; exact flagBlocks_sum_len n P νPi e
    -- Slice `[(j.1 - b) * n, (j.1 + 1) * n)` inside `[l * n, (j.1 + 1) * n)`!
    have hsub : (fun x : Fin (((flagBlocks n P νPi e).map fMap).map Sigma.fst).sum → Bool =>
        vecSlice (k := (b + 1) * n) x ((j.1 - b) * n) (by rw [hlen']; exact hbound)) =
        (fun x' : Fin ((j.1 - l) * n + n) → Bool => vecSlice (k := (b + 1) * n) x' ((j.1 - b - l) * n) (by
          have h1 : j.1 - b - l + (b + 1) = j.1 - l + 1 := by omega
          calc (j.1 - b - l) * n + (b + 1) * n = (j.1 - b - l + (b + 1)) * n := by ring
            _ = (j.1 - l + 1) * n := by rw [h1]
            _ = (j.1 - l) * n + n := by ring
            _ ≤ (j.1 - l) * n + n := le_rfl)) ∘
        (fun x => vecSlice (k := (j.1 - l) * n + n) x (l * n) (by
          rw [hlen']
          have h1 : l + (j.1 - l) + 1 ≤ N := by omega
          calc l * n + ((j.1 - l) * n + n) = (l + (j.1 - l) + 1) * n := by ring
            _ ≤ N * n := Nat.mul_le_mul_right n h1)) := by
      funext x i; unfold vecSlice; congr 1; apply Fin.ext; dsimp only
      have h1 : l + (j.1 - b - l) = j.1 - b := by omega
      symm
      calc l * n + ((j.1 - b - l) * n + i.1) = (l + (j.1 - b - l)) * n + i.1 := by ring
        _ = (j.1 - b) * n + i.1 := by rw [h1]
    rw [hsub, ← probDist_map_comp]
    have hmid' : (concatInputList ((flagBlocks n P νPi e).map fMap)).map
        (fun x => vecSlice (k := (j.1 - l) * n + n) x (l * n) (by
          rw [hlen']
          have h1 : l + (j.1 - l) + 1 ≤ N := by omega
          calc l * n + ((j.1 - l) * n + n) = (l + (j.1 - l) + 1) * n := by ring
            _ ≤ N * n := Nat.mul_le_mul_right n h1)) = concatDist (P.nu ((j.1 - l) * n)).snd νPi.snd := by
      have hcast : ∀ {lsA lsB : List (Σ k : ℕ, ProbDist (Fin k → Bool))} (heq : lsA = lsB)
          {kA kB : ℕ} (hk : kA = kB)
          (hA : kA + ((j.1 - l) * n + n) ≤ (lsA.map Sigma.fst).sum)
          (hB : kB + ((j.1 - l) * n + n) ≤ (lsB.map Sigma.fst).sum),
          (concatInputList lsA).map (fun x => vecSlice x kA hA) =
          (concatInputList lsB).map (fun x => vecSlice x kB hB) := by
        intro lsA lsB heq kA kB hk hA hB; subst heq; subst hk; rfl
      rw [hcast hmap_eq hk1.symm _ (by simp)]
      rw [hpair] at hmid
      exact hmid
    rw [hmid']
    -- Finally, slicing the tail `[(j.1 - b - l) * n, (j.1 - l) * n + n)` of `concatDist (P.nu ((j.1 - l) * n)).snd νPi.snd`
    -- yields `reindexDist _ (concatDist (P.nu (b * n)).snd νPi.snd)` by `P.nu_snd_slice`!
    apply probDist_ext; intro x
    let eR := Equiv.arrowCongr (finCongr (by ring : b * n + n = (b + 1) * n)) (Equiv.refl Bool)
    have hRHS : (reindexDist (by ring : b * n + n = (b + 1) * n) (concatDist (P.nu (b * n)).snd νPi.snd)).pmf x =
        (P.nu (b * n)).snd.pmf (vecPrefix (eR.symm x) (Nat.le_add_right _ _)) *
          νPi.snd.pmf (vecSlice (eR.symm x) (b * n) (le_refl _)) := by
      unfold reindexDist ProbDist.map; dsimp only
      rw [Finset.sum_eq_single (eR.symm x)]
      · rw [if_pos (eR.apply_symm_apply x), concatDist_pmf]
      · intro y _ hne
        have hne' : eR y ≠ x := fun h => hne (by rw [← h, eR.symm_apply_apply])
        rw [if_neg hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hRHS]
    -- Compute LHS by splitting `Fin ((j.1 - l) * n + n) → Bool` into `(x1, x2)`!
    let eS : ((Fin ((j.1 - l) * n) → Bool) × (Fin n → Bool)) ≃ (Fin ((j.1 - l) * n + n) → Bool) :=
      { toFun := fun p => vecAppend p.1 p.2
        invFun := fun v => (vecPrefix v (Nat.le_add_right _ _), vecSlice v ((j.1 - l) * n) (le_refl _))
        left_inv := fun ⟨a, c⟩ => Prod.ext
          (funext fun i => by change (if h : i.1 < (j.1 - l) * n then a ⟨i.1, h⟩ else _) = a i; rw [dif_pos i.2])
          (funext fun i => by
            have hnot : ¬ ((j.1 - l) * n + i.1 < (j.1 - l) * n) := by omega
            change (if h : (j.1 - l) * n + i.1 < (j.1 - l) * n then _ else c ⟨(j.1 - l) * n + i.1 - (j.1 - l) * n, by omega⟩) = c i
            rw [dif_neg hnot]; congr 1; apply Fin.ext; dsimp only; omega)
        right_inv := fun v => funext fun i => by
          by_cases h : i.1 < (j.1 - l) * n
          · change (if h' : i.1 < (j.1 - l) * n then v ⟨i.1, by omega⟩ else _) = v i; rw [dif_pos h]
          · change (if h' : i.1 < (j.1 - l) * n then _ else v ⟨(j.1 - l) * n + (i.1 - (j.1 - l) * n), by omega⟩) = v i
            rw [dif_neg h]; congr 1; apply Fin.ext; dsimp only; omega }
    unfold ProbDist.map; dsimp only
    rw [← Fintype.sum_equiv eS _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hpmfS : ∀ a c, (concatDist (P.nu ((j.1 - l) * n)).snd νPi.snd).pmf (eS (a, c)) =
        (P.nu ((j.1 - l) * n)).snd.pmf a * νPi.snd.pmf c := fun a c => by
      rw [concatDist_pmf]
      have h1 : vecPrefix (eS (a, c)) (Nat.le_add_right _ _) = a := (eS.left_inv (a, c)) |> congrArg Prod.fst
      have h2 : vecSlice (eS (a, c)) ((j.1 - l) * n) (le_refl _) = c := (eS.left_inv (a, c)) |> congrArg Prod.snd
      rw [h1, h2]
    simp_rw [hpmfS]
    have hcond : ∀ a c,
        vecSlice (eS (a, c)) ((j.1 - b - l) * n) (by
          have h1 : j.1 - b - l + (b + 1) = j.1 - l + 1 := by omega
          calc (j.1 - b - l) * n + (b + 1) * n = (j.1 - b - l + (b + 1)) * n := by ring
            _ = (j.1 - l + 1) * n := by rw [h1]
            _ = (j.1 - l) * n + n := by ring
            _ ≤ (j.1 - l) * n + n := le_rfl) = x ↔
        vecSlice a ((j.1 - b - l) * n) (by
          have h1 : j.1 - b - l + b = j.1 - l := by omega
          calc (j.1 - b - l) * n + b * n = (j.1 - b - l + b) * n := by ring
            _ = (j.1 - l) * n := by rw [h1]
            _ ≤ (j.1 - l) * n := le_rfl) =
          vecPrefix (eR.symm x) (Nat.le_add_right _ _) ∧
        c = vecSlice (eR.symm x) (b * n) (le_refl _) := by
      intro a c
      have hjl : (j.1 - b - l) * n + b * n = (j.1 - l) * n := by
        have : j.1 - b - l + b = j.1 - l := by omega
        calc (j.1 - b - l) * n + b * n = (j.1 - b - l + b) * n := by ring
          _ = (j.1 - l) * n := by rw [this]
      constructor
      · intro h; constructor
        · funext i
          have hi := congrFun h ⟨i.1, by nlinarith [i.2]⟩
          have hlt : (j.1 - b - l) * n + i.1 < (j.1 - l) * n := by omega
          change (if h' : (j.1 - b - l) * n + i.1 < (j.1 - l) * n then
            a ⟨(j.1 - b - l) * n + i.1, h'⟩ else _) = x ⟨i.1, by nlinarith [i.2]⟩ at hi
          rw [dif_pos hlt] at hi
          exact hi
        · funext i
          have hi := congrFun h ⟨b * n + i.1, by nlinarith [i.2]⟩
          have hnot : ¬ ((j.1 - b - l) * n + (b * n + i.1) < (j.1 - l) * n) := by omega
          change (if h' : (j.1 - b - l) * n + (b * n + i.1) < (j.1 - l) * n then _
            else c ⟨(j.1 - b - l) * n + (b * n + i.1) - (j.1 - l) * n, by omega⟩) =
            x ⟨b * n + i.1, by nlinarith [i.2]⟩ at hi
          rw [dif_neg hnot] at hi
          have hidx : (⟨(j.1 - b - l) * n + (b * n + i.1) - (j.1 - l) * n, by omega⟩ : Fin n) = i :=
            Fin.ext (by dsimp only; omega)
          rw [hidx] at hi; exact hi
      · rintro ⟨h1, h2⟩; funext i
        by_cases hlt : i.1 < b * n
        · have hlt' : (j.1 - b - l) * n + i.1 < (j.1 - l) * n := by omega
          change (if h' : (j.1 - b - l) * n + i.1 < (j.1 - l) * n then
            a ⟨(j.1 - b - l) * n + i.1, h'⟩ else _) = x i
          rw [dif_pos hlt']
          exact congrFun h1 ⟨i.1, hlt⟩
        · have hbn : (b + 1) * n = b * n + n := by ring
          have hi_lt : i.1 < b * n + n := by linarith [i.2]
          have hnot' : ¬ ((j.1 - b - l) * n + i.1 < (j.1 - l) * n) := by omega
          change (if h' : (j.1 - b - l) * n + i.1 < (j.1 - l) * n then _
            else c ⟨(j.1 - b - l) * n + i.1 - (j.1 - l) * n, by omega⟩) = x i
          rw [dif_neg hnot']
          have h2i := congrFun h2 ⟨i.1 - b * n, by omega⟩
          have hidx : (⟨(j.1 - b - l) * n + i.1 - (j.1 - l) * n, by omega⟩ : Fin n) = ⟨i.1 - b * n, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hidx, h2i]
          change x ⟨b * n + (i.1 - b * n), by omega⟩ = x i
          congr 1; apply Fin.ext; dsimp only; omega
    simp_rw [hcond]
    rw [Finset.sum_comm, Finset.sum_eq_single (vecSlice (eR.symm x) (b * n) (le_refl _))]
    · simp only [and_true]
      have hsliceP := P.nu_snd_slice (L := (j.1 - l) * n) (k := (j.1 - b - l) * n) (m := b * n)
        (by
          have h1 : j.1 - b - l + b = j.1 - l := by omega
          calc (j.1 - b - l) * n + b * n = (j.1 - b - l + b) * n := by ring
            _ = (j.1 - l) * n := by rw [h1]
            _ ≤ (j.1 - l) * n := le_rfl)
      have hpmfP := congrArg (fun Q => Q.pmf (vecPrefix (eR.symm x) (Nat.le_add_right _ _))) hsliceP
      unfold ProbDist.map at hpmfP; dsimp only at hpmfP
      rw [← hpmfP, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
    · intro c _ hne; apply Finset.sum_eq_zero; intro a _; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

end InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket
