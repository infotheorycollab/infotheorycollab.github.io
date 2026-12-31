import InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoffSupport.Wronskian

/-!
# Theorem 2 (`thm:delta-bl`): Coupled Recursive `Δ_ℓ` Brascamp–Lieb Inequality and Linear Bound

Formalizes Theorem 2 of `paper/frs-list-recovery-radius-tradeoff/main.tex`:
1. Coupled and complementary splitting inequalities for `Δ_ℓ(S mod K)` (eq. (12)).
2. Elementary tight-subspace / single-weight reduction (`bl_max_tight_or_single`) over arbitrary
   fields via finite dimension-tuple minimization (reusable for Theorem 5(2) and 5(3)).
3. Coupled recursive bound `C_BL(ℓ, m) ≤ F(ℓ, m)` (eq. (9)).
4. Young-diagram hyperbola lemma and linear upper bound `F(ℓ, m) ≤ A_ℓ * m - β_{ℓ,m}` (eq. (10)).
5. Exact values `F(3, 8) = 11`, `F(3, 9) = 12`, `F(2, 16) = 26`, `F(4, 16) = 31`, and general
   FRS achievability `ρ*(R, ℓ, a) ≥ 1 - (ℓ + F(ℓ, M) * R) / M` (eq. (11)).
-/

/-! ### 1. Computable Partition Recursion `F(ℓ, m)` (100% Structurally Recursive) -/

namespace InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoff

open Finset Module

/-- Fuel-bounded generator of all nonincreasing positive-integer partitions of `n` with parts
at most `maxPart`. Structurally recursive on `fuel` for fast kernel reduction. -/
def partitionsDescAux : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => []
  | _ + 1, 0, _ => [[]]
  | _ + 1, _ + 1, 0 => []
  | fuel + 1, n + 1, maxPart + 1 =>
    let withMax :=
      if maxPart + 1 ≤ n + 1 then
        (partitionsDescAux fuel (n + 1 - (maxPart + 1)) (maxPart + 1)).map (fun p => (maxPart + 1) :: p)
      else []
    withMax ++ partitionsDescAux fuel (n + 1) maxPart

/-- All nonincreasing positive-integer partitions of `n` with parts at most `maxPart`. -/
def partitionsDesc (n maxPart : ℕ) : List (List ℕ) :=
  partitionsDescAux (n + maxPart + 1) n maxPart

/-- Conjugate partition entry `c_t = |{x : r_x ≥ t}|`. -/
def conjPart (r : List ℕ) (t : ℕ) : ℕ :=
  r.countP (fun x => decide (t ≤ x))

/-- Bottom-up row `[F(ℓ, 0), F(ℓ, 1), ..., F(ℓ, m)]` given the table `prevRows` of rows `0..ℓ-1`. -/
def FRow (ℓ : ℕ) (prevRows : List (List ℕ)) : ℕ → List ℕ
  | 0 => [0]
  | 1 => [0, 0]
  | 2 => if ℓ = 0 then [0, 0, 0] else [0, 0, 1]
  | m + 3 =>
    let tbl := FRow ℓ prevRows (m + 2)
    let lookup (k : ℕ) : ℕ := tbl.getD k 0
    let val :=
      if ℓ = 0 then 0
      else if ℓ = 1 then m + 2
      else
        let parts := partitionsDesc (m + 3) (m + 2)
        parts.foldl (fun acc r =>
          match r with
          | [] => acc
          | r₁ :: _ =>
            if r₁ < 2 ∨ r.length < 2 then acc
            else
              let s1 := r.foldl (fun a x => a + lookup x) 0
              let lim := min ℓ r₁
              let s2 := (List.range lim).foldl (fun a idx =>
                let t := idx + 1
                let ct := conjPart r t
                if t = 1 then a + lookup ct
                else
                  let ℓ' := ℓ / t
                  a + (prevRows.getD ℓ' []).getD ct 0) 0
              max acc (s1 + s2)) (m + 2)
    tbl ++ [val]

/-- Full DP table of rows `0..L`, each of length `m + 1`. Structurally recursive on `L`. -/
def FTableAll : ℕ → ℕ → List (List ℕ)
  | 0, m => [List.replicate (m + 1) 0]
  | ℓ + 1, m =>
    let prev := FTableAll ℓ m
    prev ++ [FRow (ℓ + 1) prev m]

/-- Exact value of the coupled recursion `F(ℓ, m)` (eq. (9)), structurally recursive and computable. -/
def F_rec (ℓ m : ℕ) : ℕ :=
  ((FTableAll ℓ m).getD ℓ []).getD m 0

/-! ### 2. Exact Values of `F(ℓ, m)` Verified by Kernel Computation -/

set_option maxRecDepth 200000 in
theorem F_rec_3_8 : F_rec 3 8 = 11 := by decide
set_option maxRecDepth 200000 in
theorem F_rec_3_9 : F_rec 3 9 = 12 := by decide
set_option maxRecDepth 200000 in
theorem F_rec_2_16 : F_rec 2 16 = 26 := by decide
set_option maxRecDepth 200000 in
theorem F_rec_4_16 : F_rec 4 16 = 31 := by decide

noncomputable section

/-! ### 3. Structural Specification of `F(ℓ, m)` for Induction Proofs -/

lemma getD_append_right_eq {α : Type*} (L : List α) (x d : α) :
    (L ++ [x]).getD L.length d = x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self,
      List.getElem?_cons_zero, Option.getD_some]

lemma getD_append_left_eq {α : Type*} (L : List α) (x d : α) {i : ℕ} (hi : i < L.length) :
    (L ++ [x]).getD i d = L.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD]

lemma sum_map_toList {α : Type*} (s : Finset α) (f : α → ℕ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl

lemma FRow_length (ℓ : ℕ) (prevRows : List (List ℕ)) (m : ℕ) :
    (FRow ℓ prevRows m).length = m + 1 := by
  induction m with
  | zero => simp [FRow]
  | succ m ih =>
    match m with
    | 0 => simp [FRow]
    | 1 => simp [FRow]; split_ifs <;> rfl
    | k + 2 =>
      simp only [FRow, List.length_append, List.length_singleton]
      omega

lemma FTableAll_length (L m : ℕ) : (FTableAll L m).length = L + 1 := by
  induction L with
  | zero => simp [FTableAll]
  | succ L ih =>
    simp only [FTableAll, List.length_append, List.length_singleton]
    omega

lemma FRow_getD_le (ℓ : ℕ) (prevRows : List (List ℕ)) (m k : ℕ) (hk : k ≤ m) :
    (FRow ℓ prevRows m).getD k 0 = (FRow ℓ prevRows k).getD k 0 := by
  induction m with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ m ih =>
    by_cases hkm : k = m + 1
    · subst hkm; rfl
    · have hk_le : k ≤ m := by omega
      rw [← ih hk_le]
      match m with
      | 0 =>
        have hk0 : k = 0 := by omega
        subst hk0; simp [FRow]
      | 1 =>
        interval_cases k <;> simp [FRow] <;> split_ifs <;> rfl
      | n + 2 =>
        simp only [FRow]
        have hlen : k < (FRow ℓ prevRows (n + 2)).length := by
          rw [FRow_length]; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlen, ← List.getD_eq_getElem?_getD]

lemma mem_partitionsDescAux_of_sorted_sum : ∀ (fuel n maxPart : ℕ) (r : List ℕ),
    n + maxPart < fuel →
    r.sum = n → (∀ x ∈ r, 1 ≤ x) → (∀ x ∈ r, x ≤ maxPart) → r.Pairwise (· ≥ ·) →
    r ∈ partitionsDescAux fuel n maxPart
  | 0, _, _, _, hfuel, _, _, _, _ => by omega
  | _ + 1, 0, _, r, _, hsum, hpos, _, _ => by
    have hr : r = [] := by
      cases r with
      | nil => rfl
      | cons a t =>
        have := hpos a (by simp)
        simp only [List.sum_cons] at hsum; omega
    subst hr; simp [partitionsDescAux]
  | _ + 1, _ + 1, 0, r, _, hsum, hpos, hle, _ => by
    cases r with
    | nil => simp at hsum
    | cons a t =>
      have := hpos a (by simp)
      have := hle a (by simp)
      omega
  | fuel + 1, n + 1, maxPart + 1, r, hfuel, hsum, hpos, hle, hsort => by
    rw [partitionsDescAux, List.mem_append]
    cases r with
    | nil => simp at hsum
    | cons a t =>
      have ha_le : a ≤ maxPart + 1 := hle a (by simp)
      by_cases ha_eq : a = maxPart + 1
      · subst ha_eq
        left
        have hle_n : maxPart + 1 ≤ n + 1 := by simp only [List.sum_cons] at hsum; omega
        rw [ite_eq_left hle_n, List.mem_map]
        refine ⟨t, mem_partitionsDescAux_of_sorted_sum fuel (n + 1 - (maxPart + 1)) (maxPart + 1) t
          (by omega) (by simp only [List.sum_cons] at hsum; omega)
          (fun x hx => hpos x (List.mem_cons_of_mem _ hx))
          (fun x hx => (List.pairwise_cons.mp hsort).1 x hx)
          (List.pairwise_cons.mp hsort).2, rfl⟩
      · right
        refine mem_partitionsDescAux_of_sorted_sum fuel (n + 1) maxPart (a :: t)
          (by omega) hsum hpos ?_ hsort
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxt
        · omega
        · have := (List.pairwise_cons.mp hsort).1 x hxt; omega

lemma mem_partitionsDesc_of_sorted_sum (r : List ℕ) (n maxPart : ℕ)
    (hsum : r.sum = n) (hpos : ∀ x ∈ r, 1 ≤ x) (hle : ∀ x ∈ r, x ≤ maxPart)
    (hsort : r.Pairwise (· ≥ ·)) :
    r ∈ partitionsDesc n maxPart :=
  mem_partitionsDescAux_of_sorted_sum (n + maxPart + 1) n maxPart r (by omega) hsum hpos hle hsort

lemma partitionsDescAux_spec : ∀ (fuel n maxPart : ℕ) (r : List ℕ),
    r ∈ partitionsDescAux fuel n maxPart →
    r.sum = n ∧ (∀ x ∈ r, 1 ≤ x ∧ x ≤ maxPart) ∧ r.Pairwise (· ≥ ·)
  | 0, _, _, _, hr => by simp [partitionsDescAux] at hr
  | _ + 1, 0, _, r, hr => by
    simp only [partitionsDescAux, List.mem_singleton] at hr
    subst hr; simp
  | _ + 1, _ + 1, 0, _, hr => by simp [partitionsDescAux] at hr
  | fuel + 1, n + 1, maxPart + 1, r, hr => by
    rw [partitionsDescAux, List.mem_append] at hr
    rcases hr with h1 | h2
    · by_cases hle : maxPart + 1 ≤ n + 1
      · rw [ite_eq_left hle, List.mem_map] at h1
        rcases h1 with ⟨t, ht, rfl⟩
        obtain ⟨hsum, hbnd, hsort⟩ := partitionsDescAux_spec fuel (n + 1 - (maxPart + 1)) (maxPart + 1) t ht
        refine ⟨by simp [hsum]; omega, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hxt
          · exact ⟨by omega, le_rfl⟩
          · exact hbnd x hxt
        · rw [List.pairwise_cons]
          exact ⟨fun x hx => (hbnd x hx).2, hsort⟩
      · rw [ite_eq_right hle] at h1; simp at h1
    · obtain ⟨hsum, hbnd, hsort⟩ := partitionsDescAux_spec fuel (n + 1) maxPart r h2
      refine ⟨hsum, fun x hx => ⟨(hbnd x hx).1, le_trans (hbnd x hx).2 (Nat.le_succ _)⟩, hsort⟩

lemma partitionsDesc_spec (r : List ℕ) (n maxPart : ℕ) (hr : r ∈ partitionsDesc n maxPart) :
    r.sum = n ∧ (∀ x ∈ r, 1 ≤ x ∧ x ≤ maxPart) ∧ r.Pairwise (· ≥ ·) :=
  partitionsDescAux_spec (n + maxPart + 1) n maxPart r hr

lemma FRow_congr_prev (ℓ m : ℕ) (p₁ p₂ : List (List ℕ))
    (h : ∀ ℓ' < ℓ, ∀ k ≤ m, (p₁.getD ℓ' []).getD k 0 = (p₂.getD ℓ' []).getD k 0) :
    FRow ℓ p₁ m = FRow ℓ p₂ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    match m with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      simp only [FRow]
      have htbl : FRow ℓ p₁ (k + 2) = FRow ℓ p₂ (k + 2) :=
        ih (fun ℓ' hℓ' u hu => h ℓ' hℓ' u (by omega))
      rw [htbl]
      congr 1; congr 1
      by_cases h0 : ℓ = 0
      · simp [h0]
      by_cases h1 : ℓ = 1
      · simp [h0, h1]
      simp only [h0, h1, ↓reduceIte]
      have hitem : ∀ r, r ∈ partitionsDesc (k + 3) (k + 2) → ∀ init : ℕ,
          (match r with
          | [] => init
          | r₁ :: _ =>
            if r₁ < 2 ∨ r.length < 2 then init
            else
              let s1 := r.foldl (fun a x => a + (FRow ℓ p₂ (k + 2)).getD x 0) 0
              let lim := min ℓ r₁
              let s2 := (List.range lim).foldl (fun a idx =>
                let t := idx + 1
                let ct := conjPart r t
                if t = 1 then a + (FRow ℓ p₂ (k + 2)).getD ct 0
                else a + (p₁.getD (ℓ / t) []).getD ct 0) 0
              max init (s1 + s2)) =
          (match r with
          | [] => init
          | r₁ :: _ =>
            if r₁ < 2 ∨ r.length < 2 then init
            else
              let s1 := r.foldl (fun a x => a + (FRow ℓ p₂ (k + 2)).getD x 0) 0
              let lim := min ℓ r₁
              let s2 := (List.range lim).foldl (fun a idx =>
                let t := idx + 1
                let ct := conjPart r t
                if t = 1 then a + (FRow ℓ p₂ (k + 2)).getD ct 0
                else a + (p₂.getD (ℓ / t) []).getD ct 0) 0
              max init (s1 + s2)) := by
        intro r hr_mem init
        cases r with
        | nil => rfl
        | cons r₁ rest =>
          dsimp only
          split_ifs with hc
          · rfl
          · congr 2
            obtain ⟨hsum, hbnd, _⟩ := partitionsDesc_spec (r₁ :: rest) (k + 3) (k + 2) hr_mem
            have hct_le : ∀ t, conjPart (r₁ :: rest) t ≤ k + 3 := fun t => by
              have h1 : conjPart (r₁ :: rest) t ≤ (r₁ :: rest).length := List.countP_le_length
              have h2 : (r₁ :: rest).length ≤ (r₁ :: rest).sum := by
                have hgen : ∀ M : List ℕ, (∀ x ∈ M, 1 ≤ x) → M.length ≤ M.sum := by
                  intro M; induction M with
                  | nil => intro _; simp
                  | cons x xs ihx =>
                    intro hM; have := hM x (by simp)
                    have := ihx (fun y hy => hM y (List.mem_cons_of_mem _ hy))
                    simp only [List.length_cons, List.sum_cons]; omega
                exact hgen _ (fun x hx => (hbnd x hx).1)
              omega
            have hfold_s2 : ∀ (M : List ℕ) (a : ℕ),
                M.foldl (fun z idx =>
                  let t := idx + 1
                  let ct := conjPart (r₁ :: rest) t
                  if t = 1 then z + (FRow ℓ p₂ (k + 2)).getD ct 0
                  else z + (p₁.getD (ℓ / t) []).getD ct 0) a =
                M.foldl (fun z idx =>
                  let t := idx + 1
                  let ct := conjPart (r₁ :: rest) t
                  if t = 1 then z + (FRow ℓ p₂ (k + 2)).getD ct 0
                  else z + (p₂.getD (ℓ / t) []).getD ct 0) a := by
              intro M; induction M with
              | nil => intro a; rfl
              | cons idx idxs ihidx =>
                intro a; simp only [List.foldl_cons]
                by_cases hidx : idx + 1 = 1
                · simp only [hidx, ↓reduceIte]; exact ihidx _
                · simp only [hidx, ↓reduceIte]
                  have hlt : ℓ / (idx + 1) < ℓ := Nat.div_lt_self (by omega) (by omega)
                  rw [h _ hlt _ (hct_le _)]
                  exact ihidx _
            exact hfold_s2 _ 0
      have hstep : ∀ (L : List (List ℕ)) (init : ℕ),
          (∀ r ∈ L, r ∈ partitionsDesc (k + 3) (k + 2)) →
          L.foldl (fun acc r =>
            match r with
            | [] => acc
            | r₁ :: _ =>
              if r₁ < 2 ∨ r.length < 2 then acc
              else
                let s1 := r.foldl (fun a x => a + (FRow ℓ p₂ (k + 2)).getD x 0) 0
                let lim := min ℓ r₁
                let s2 := (List.range lim).foldl (fun a idx =>
                  let t := idx + 1
                  let ct := conjPart r t
                  if t = 1 then a + (FRow ℓ p₂ (k + 2)).getD ct 0
                  else a + (p₁.getD (ℓ / t) []).getD ct 0) 0
                max acc (s1 + s2)) init =
          L.foldl (fun acc r =>
            match r with
            | [] => acc
            | r₁ :: _ =>
              if r₁ < 2 ∨ r.length < 2 then acc
              else
                let s1 := r.foldl (fun a x => a + (FRow ℓ p₂ (k + 2)).getD x 0) 0
                let lim := min ℓ r₁
                let s2 := (List.range lim).foldl (fun a idx =>
                  let t := idx + 1
                  let ct := conjPart r t
                  if t = 1 then a + (FRow ℓ p₂ (k + 2)).getD ct 0
                  else a + (p₂.getD (ℓ / t) []).getD ct 0) 0
                max acc (s1 + s2)) init := by
        intro L
        induction L with
        | nil => intro init _; rfl
        | cons r rs ihrs =>
          intro init hsub
          simp only [List.foldl_cons]
          rw [hitem r (hsub r (by simp)) init]
          exact ihrs _ (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
      exact hstep _ _ (fun _ h => h)

lemma FTableAll_getD_eq_F_rec (L M ℓ k : ℕ) (hℓ : ℓ ≤ L) (hk : k ≤ M) :
    ((FTableAll L M).getD ℓ []).getD k 0 = F_rec ℓ k := by
  induction L generalizing ℓ k M with
  | zero =>
    have hℓ0 : ℓ = 0 := by omega
    subst hℓ0
    simp only [F_rec, FTableAll, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
    rw [List.getElem?_replicate, ite_eq_left (by omega), Option.getD_some,
        List.getElem?_replicate, ite_eq_left (by omega), Option.getD_some]
  | succ L ih =>
    by_cases hℓL : ℓ ≤ L
    · have hlen : ℓ < (FTableAll L M).length := by rw [FTableAll_length]; omega
      simp only [FTableAll]
      rw [getD_append_left_eq _ _ _ hlen]
      exact ih M ℓ k hℓL hk
    · have hℓeq : ℓ = L + 1 := by omega
      subst hℓeq
      simp only [FTableAll, F_rec]
      have h1 := getD_append_right_eq (FTableAll L M) (FRow (L + 1) (FTableAll L M) M) []
      rw [FTableAll_length L M] at h1
      have h2 := getD_append_right_eq (FTableAll L k) (FRow (L + 1) (FTableAll L k) k) []
      rw [FTableAll_length L k] at h2
      rw [h1, h2]
      rw [FRow_getD_le (L + 1) (FTableAll L M) M k hk]
      congr 1
      refine FRow_congr_prev (L + 1) k (FTableAll L M) (FTableAll L k) fun ℓ' hℓ' u hu => ?_
      rw [ih M ℓ' u (by omega) (le_trans hu hk), ih k ℓ' u (by omega) hu]

lemma F_rec_zero_left (m : ℕ) : F_rec 0 m = 0 := by
  simp only [F_rec, FTableAll, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
    List.getElem?_replicate, Nat.lt_succ_self, ↓reduceIte]

lemma F_rec_one (m : ℕ) : F_rec 1 m = m - 1 := by
  match m with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | k + 3 =>
    have h1 := getD_append_right_eq (FTableAll 0 (k + 3)) (FRow 1 (FTableAll 0 (k + 3)) (k + 3)) []
    rw [FTableAll_length 0 (k + 3)] at h1
    have h2 := getD_append_right_eq (FRow 1 (FTableAll 0 (k + 3)) (k + 2)) (k + 2) 0
    rw [FRow_length] at h2
    change ((FTableAll 0 (k + 3) ++ [FRow 1 (FTableAll 0 (k + 3)) (k + 3)]).getD 1 []).getD (k + 3) 0 = k + 2
    rw [h1]
    change ((FRow 1 (FTableAll 0 (k + 3)) (k + 2)) ++ [k + 2]).getD (k + 3) 0 = k + 2
    exact h2

lemma F_rec_zero_right (ℓ : ℕ) : F_rec ℓ 0 = 0 := by
  match ℓ with
  | 0 => exact F_rec_zero_left 0
  | ℓ + 1 =>
    have h1 := getD_append_right_eq (FTableAll ℓ 0) (FRow (ℓ + 1) (FTableAll ℓ 0) 0) []
    rw [FTableAll_length ℓ 0] at h1
    change ((FTableAll ℓ 0 ++ [FRow (ℓ + 1) (FTableAll ℓ 0) 0]).getD (ℓ + 1) []).getD 0 0 = 0
    rw [h1]; rfl

lemma F_rec_one_right (ℓ : ℕ) : F_rec ℓ 1 = 0 := by
  match ℓ with
  | 0 => exact F_rec_zero_left 1
  | ℓ + 1 =>
    have h1 := getD_append_right_eq (FTableAll ℓ 1) (FRow (ℓ + 1) (FTableAll ℓ 1) 1) []
    rw [FTableAll_length ℓ 1] at h1
    change ((FTableAll ℓ 1 ++ [FRow (ℓ + 1) (FTableAll ℓ 1) 1]).getD (ℓ + 1) []).getD 1 0 = 0
    rw [h1]; rfl

lemma F_rec_two_right (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : F_rec ℓ 2 = 1 := by
  match ℓ with
  | 0 => omega
  | ℓ + 1 =>
    have h1 := getD_append_right_eq (FTableAll ℓ 2) (FRow (ℓ + 1) (FTableAll ℓ 2) 2) []
    rw [FTableAll_length ℓ 2] at h1
    change ((FTableAll ℓ 2 ++ [FRow (ℓ + 1) (FTableAll ℓ 2) 2]).getD (ℓ + 1) []).getD 2 0 = 1
    rw [h1]; rfl

lemma foldl_add_eq_sum {α : Type*} (L : List α) (f : α → ℕ) (init : ℕ) :
    L.foldl (fun a x => a + f x) init = init + (L.map f).sum := by
  induction L generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

/-- Unfolding `F_rec (ℓ' + 2) (k + 3)` as the foldl maximum over `partitionsDesc (k + 3) (k + 2)`
expressed directly in terms of `F_rec`. -/
lemma F_rec_unfold_foldl (ℓ' k : ℕ) :
    F_rec (ℓ' + 2) (k + 3) =
      (partitionsDesc (k + 3) (k + 2)).foldl (fun acc r =>
        match r with
        | [] => acc
        | r₁ :: _ =>
          if r₁ < 2 ∨ r.length < 2 then acc
          else
            max acc ((r.map (F_rec (ℓ' + 2))).sum +
              ∑ t ∈ Finset.Icc 1 (min (ℓ' + 2) r₁), F_rec ((ℓ' + 2) / t) (conjPart r t))) (k + 2) := by
  have h1 := getD_append_right_eq (FTableAll (ℓ' + 1) (k + 3))
    (FRow (ℓ' + 2) (FTableAll (ℓ' + 1) (k + 3)) (k + 3)) []
  rw [FTableAll_length (ℓ' + 1) (k + 3)] at h1
  have hF1 : F_rec (ℓ' + 2) (k + 3) = (FRow (ℓ' + 2) (FTableAll (ℓ' + 1) (k + 3)) (k + 3)).getD (k + 3) 0 := by
    change ((FTableAll (ℓ' + 1) (k + 3) ++ [FRow (ℓ' + 2) (FTableAll (ℓ' + 1) (k + 3)) (k + 3)]).getD (ℓ' + 2) []).getD (k + 3) 0 = _
    rw [h1]
  rw [hF1]
  have h2 := getD_append_right_eq (FRow (ℓ' + 2) (FTableAll (ℓ' + 1) (k + 3)) (k + 2))
    ((partitionsDesc (k + 3) (k + 2)).foldl (fun acc r =>
      match r with
      | [] => acc
      | r₁ :: _ =>
        if r₁ < 2 ∨ r.length < 2 then acc
        else
          let s1 := r.foldl (fun a x => a + (FRow (ℓ' + 2) (FTableAll (ℓ' + 1) (k + 3)) (k + 2)).getD x 0) 0
          let lim := min (ℓ' + 2) r₁
          let s2 := (List.range lim).foldl (fun a idx =>
            let t := idx + 1
            let ct := conjPart r t
            if t = 1 then a + (FRow (ℓ' + 2) (FTableAll (ℓ' + 1) (k + 3)) (k + 2)).getD ct 0
            else a + ((FTableAll (ℓ' + 1) (k + 3)).getD ((ℓ' + 2) / t) []).getD ct 0) 0
          max acc (s1 + s2)) (k + 2)) 0
  rw [FRow_length] at h2
  have hF2 : (FRow (ℓ' + 2) (FTableAll (ℓ' + 1) (k + 3)) (k + 3)).getD (k + 3) 0 =
      (partitionsDesc (k + 3) (k + 2)).foldl (fun acc r =>
        match r with
        | [] => acc
        | r₁ :: _ =>
          if r₁ < 2 ∨ r.length < 2 then acc
          else
            let s1 := r.foldl (fun a x => a + (FRow (ℓ' + 2) (FTableAll (ℓ' + 1) (k + 3)) (k + 2)).getD x 0) 0
            let lim := min (ℓ' + 2) r₁
            let s2 := (List.range lim).foldl (fun a idx =>
              let t := idx + 1
              let ct := conjPart r t
              if t = 1 then a + (FRow (ℓ' + 2) (FTableAll (ℓ' + 1) (k + 3)) (k + 2)).getD ct 0
              else a + ((FTableAll (ℓ' + 1) (k + 3)).getD ((ℓ' + 2) / t) []).getD ct 0) 0
            max acc (s1 + s2)) (k + 2) := by
    simpa only [FRow, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
      show ℓ' + 2 ≠ 1 by omega] using h2
  rw [hF2]
  let tbl := FRow (ℓ' + 2) (FTableAll (ℓ' + 1) (k + 3)) (k + 2)
  have hlookup : ∀ u ≤ k + 2, tbl.getD u 0 = F_rec (ℓ' + 2) u := by
    intro u hu
    dsimp only [tbl]
    rw [FRow_getD_le _ _ (k + 2) u hu]
    have hcongr : FRow (ℓ' + 2) (FTableAll (ℓ' + 1) (k + 3)) u = FRow (ℓ' + 2) (FTableAll (ℓ' + 1) u) u := by
      refine FRow_congr_prev (ℓ' + 2) u _ _ fun j hj v hv => ?_
      rw [FTableAll_getD_eq_F_rec (ℓ' + 1) (k + 3) j v (by omega) (by omega),
          FTableAll_getD_eq_F_rec (ℓ' + 1) u j v (by omega) hv]
    rw [hcongr]
    have h3 := getD_append_right_eq (FTableAll (ℓ' + 1) u) (FRow (ℓ' + 2) (FTableAll (ℓ' + 1) u) u) []
    rw [FTableAll_length (ℓ' + 1) u] at h3
    change (FRow (ℓ' + 2) (FTableAll (ℓ' + 1) u) u).getD u 0 =
      ((FTableAll (ℓ' + 1) u ++ [FRow (ℓ' + 2) (FTableAll (ℓ' + 1) u) u]).getD (ℓ' + 2) []).getD u 0
    rw [h3]
  have hitem : ∀ r, r ∈ partitionsDesc (k + 3) (k + 2) → ∀ init : ℕ,
      (match r with
      | [] => init
      | r₁ :: _ =>
        if r₁ < 2 ∨ r.length < 2 then init
        else
          let s1 := r.foldl (fun a x => a + tbl.getD x 0) 0
          let lim := min (ℓ' + 2) r₁
          let s2 := (List.range lim).foldl (fun a idx =>
            let t := idx + 1
            let ct := conjPart r t
            if t = 1 then a + tbl.getD ct 0
            else a + ((FTableAll (ℓ' + 1) (k + 3)).getD ((ℓ' + 2) / t) []).getD ct 0) 0
          max init (s1 + s2)) =
      (match r with
      | [] => init
      | r₁ :: _ =>
        if r₁ < 2 ∨ r.length < 2 then init
        else
          max init ((r.map (F_rec (ℓ' + 2))).sum +
            ∑ t ∈ Finset.Icc 1 (min (ℓ' + 2) r₁), F_rec ((ℓ' + 2) / t) (conjPart r t))) := by
    intro r hr_mem init
    cases r with
    | nil => rfl
    | cons r₁ rest =>
      dsimp only
      split_ifs with hcond
      · rfl
      · push Not at hcond
        obtain ⟨hsum, hbnd, _⟩ := partitionsDesc_spec (r₁ :: rest) (k + 3) (k + 2) hr_mem
        have hs1 : (r₁ :: rest).foldl (fun a x => a + tbl.getD x 0) 0 =
            ((r₁ :: rest).map (F_rec (ℓ' + 2))).sum := by
          rw [foldl_add_eq_sum, zero_add]
          congr 1; refine List.map_congr_left fun x hx => hlookup x (hbnd x hx).2
        have hct_le : ∀ t, conjPart (r₁ :: rest) t ≤ k + 2 := fun t => by
          have h1 : conjPart (r₁ :: rest) t ≤ (r₁ :: rest).length := List.countP_le_length
          have h2 : rest.length ≤ rest.sum := by
            have hgen : ∀ M : List ℕ, (∀ x ∈ M, 1 ≤ x) → M.length ≤ M.sum := by
              intro M; induction M with
              | nil => intro _; simp
              | cons x xs ihx =>
                intro hM; have := hM x (by simp)
                have := ihx (fun y hy => hM y (List.mem_cons_of_mem _ hy))
                simp only [List.length_cons, List.sum_cons]; omega
            exact hgen rest (fun x hx => (hbnd x (List.mem_cons_of_mem _ hx)).1)
          have hr1_ge : 2 ≤ r₁ := hcond.1
          simp only [List.length_cons, List.sum_cons] at h1 hsum ⊢; omega
        have hs2 : (List.range (min (ℓ' + 2) r₁)).foldl (fun a idx =>
            let t := idx + 1
            let ct := conjPart (r₁ :: rest) t
            if t = 1 then a + tbl.getD ct 0
            else a + ((FTableAll (ℓ' + 1) (k + 3)).getD ((ℓ' + 2) / t) []).getD ct 0) 0 =
            ∑ t ∈ Finset.Icc 1 (min (ℓ' + 2) r₁), F_rec ((ℓ' + 2) / t) (conjPart (r₁ :: rest) t) := by
          have hfold2 : ∀ (M : List ℕ) (a : ℕ),
              M.foldl (fun z idx =>
                let t := idx + 1
                let ct := conjPart (r₁ :: rest) t
                if t = 1 then z + tbl.getD ct 0
                else z + ((FTableAll (ℓ' + 1) (k + 3)).getD ((ℓ' + 2) / t) []).getD ct 0) a =
              a + (M.map fun idx => F_rec ((ℓ' + 2) / (idx + 1)) (conjPart (r₁ :: rest) (idx + 1))).sum := by
            intro M; induction M with
            | nil => intro a; simp
            | cons idx idxs ihidx =>
              intro a; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
              rw [ihidx]
              by_cases hidx : idx = 0
              · subst hidx
                simp only [zero_add, ↓reduceIte, Nat.div_one, hlookup _ (hct_le 1)]; omega
              · have hne1' : idx + 1 ≠ 1 := by omega
                have hlt : (ℓ' + 2) / (idx + 1) ≤ ℓ' + 1 := by
                  have := Nat.div_lt_self (by omega : 0 < ℓ' + 2) (by omega : 1 < idx + 1); omega
                simp only [hne1', ↓reduceIte]
                rw [FTableAll_getD_eq_F_rec (ℓ' + 1) (k + 3) _ _ hlt (by have := hct_le (idx + 1); omega)]
                omega
          rw [hfold2, zero_add]
          have hrange_sum : ∀ n : ℕ, ∀ f : ℕ → ℕ,
              ((List.range n).map fun idx => f (idx + 1)).sum = ∑ t ∈ Finset.Icc 1 n, f t := by
            intro n f; induction n with
            | zero => simp
            | succ n ihn =>
              rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
                List.sum_singleton, ihn]
              have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hIcc, Finset.sum_insert (by simp), add_comm]
          exact hrange_sum (min (ℓ' + 2) r₁) (fun t => F_rec ((ℓ' + 2) / t) (conjPart (r₁ :: rest) t))
        rw [hs1, hs2]
  have hstep : ∀ (L : List (List ℕ)) (init : ℕ),
      (∀ r ∈ L, r ∈ partitionsDesc (k + 3) (k + 2)) →
      L.foldl (fun acc r =>
        match r with
        | [] => acc
        | r₁ :: _ =>
          if r₁ < 2 ∨ r.length < 2 then acc
          else
            let s1 := r.foldl (fun a x => a + tbl.getD x 0) 0
            let lim := min (ℓ' + 2) r₁
            let s2 := (List.range lim).foldl (fun a idx =>
              let t := idx + 1
              let ct := conjPart r t
              if t = 1 then a + tbl.getD ct 0
              else a + ((FTableAll (ℓ' + 1) (k + 3)).getD ((ℓ' + 2) / t) []).getD ct 0) 0
            max acc (s1 + s2)) init =
      L.foldl (fun acc r =>
        match r with
        | [] => acc
        | r₁ :: _ =>
          if r₁ < 2 ∨ r.length < 2 then acc
          else
            max acc ((r.map (F_rec (ℓ' + 2))).sum +
              ∑ t ∈ Finset.Icc 1 (min (ℓ' + 2) r₁), F_rec ((ℓ' + 2) / t) (conjPart r t))) init := by
    intro L
    induction L with
    | nil => intro init _; rfl
    | cons r rs ihrs =>
      intro init hsub
      simp only [List.foldl_cons]
      rw [hitem r (hsub r (by simp)) init]
      exact ihrs _ (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
  exact hstep _ _ (fun _ h => h)

lemma F_rec_ge_sub_one (ℓ m : ℕ) (hℓ : 1 ≤ ℓ) : m - 1 ≤ F_rec ℓ m := by
  match ℓ with
  | 0 => omega
  | 1 => rw [F_rec_one]
  | ℓ' + 2 =>
    match m with
    | 0 => rw [F_rec_zero_right]
    | 1 => rw [F_rec_one_right]
    | 2 => rw [F_rec_two_right _ hℓ]
    | k + 3 =>
      rw [F_rec_unfold_foldl]
      have hfold : ∀ (L : List (List ℕ)) (init : ℕ) (f : ℕ → List ℕ → ℕ),
          (∀ a x, a ≤ f a x) → init ≤ L.foldl f init := by
        intro L; induction L with
        | nil => intro init _ _; exact le_rfl
        | cons x xs ih =>
          intro init f hf; simp only [List.foldl_cons]
          exact le_trans (hf init x) (ih (f init x) f hf)
      have hstep := hfold (partitionsDesc (k + 3) (k + 2)) (k + 2)
        (fun acc r => match r with
          | [] => acc
          | r₁ :: _ =>
            if r₁ < 2 ∨ r.length < 2 then acc
            else max acc ((r.map (F_rec (ℓ' + 2))).sum +
              ∑ t ∈ Finset.Icc 1 (min (ℓ' + 2) r₁), F_rec ((ℓ' + 2) / t) (conjPart r t)))
        (fun a r => by
          cases r with
          | nil => exact le_rfl
          | cons r₁ t =>
            dsimp only
            split_ifs
            · exact le_rfl
            · exact le_max_left _ _)
      simpa using hstep

lemma F_rec_le_of_forall (ℓ' k B : ℕ)
    (hbase : k + 2 ≤ B)
    (hpart : ∀ r ∈ partitionsDesc (k + 3) (k + 2),
      ∀ r₁ rest, r = r₁ :: rest → 2 ≤ r₁ → 2 ≤ r.length →
      (r.map (F_rec (ℓ' + 2))).sum +
        ∑ t ∈ Finset.Icc 1 (min (ℓ' + 2) r₁), F_rec ((ℓ' + 2) / t) (conjPart r t) ≤ B) :
    F_rec (ℓ' + 2) (k + 3) ≤ B := by
  rw [F_rec_unfold_foldl]
  have hfold : ∀ (L : List (List ℕ)) (init : ℕ), init ≤ B →
      (∀ r ∈ L, r ∈ partitionsDesc (k + 3) (k + 2)) →
      L.foldl (fun acc r =>
        match r with
        | [] => acc
        | r₁ :: _ =>
          if r₁ < 2 ∨ r.length < 2 then acc
          else
            max acc ((r.map (F_rec (ℓ' + 2))).sum +
              ∑ t ∈ Finset.Icc 1 (min (ℓ' + 2) r₁), F_rec ((ℓ' + 2) / t) (conjPart r t))) init ≤ B := by
    intro L; induction L with
    | nil => intro init hinit _; exact hinit
    | cons r rs ihrs =>
      intro init hinit hsub
      simp only [List.foldl_cons]
      apply ihrs _ _ (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
      cases hr_eq : r with
      | nil => exact hinit
      | cons r₁ rest =>
        dsimp only
        split_ifs with hc
        · exact hinit
        · push Not at hc
          have hr_mem := hsub r (by simp)
          rw [hr_eq] at hr_mem
          exact max_le hinit (hpart _ hr_mem r₁ rest rfl hc.1 hc.2)
  exact hfold _ (k + 2) hbase (fun _ h => h)

/-- Any nontrivial sorted partition `r` of `m` (`p ≥ 2`, `r₁ ≥ 2`) satisfies the coupled recursion
inequality `∑ x ∈ r, F(ℓ, x) + ∑ t = 1..min(ℓ, r₁), F(ℓ / t, c_t) ≤ F(ℓ, m)`. -/
lemma F_rec_ge_partition (ℓ m : ℕ) (hℓ : 2 ≤ ℓ) (r : List ℕ)
    (hsum : r.sum = m) (hpos : ∀ x ∈ r, 1 ≤ x) (hsort : r.Pairwise (· ≥ ·))
    (hlen : 2 ≤ r.length) (hr1 : ∀ r₁ t, r = r₁ :: t → 2 ≤ r₁) :
    (r.map (F_rec ℓ)).sum +
      ∑ t ∈ Finset.Icc 1 (min ℓ (r.headD 0)), F_rec (ℓ / t) (conjPart r t) ≤ F_rec ℓ m := by
  match ℓ with
  | 0 | 1 => omega
  | ℓ' + 2 =>
    cases r with
    | nil => simp at hlen
    | cons r₁ rest =>
      have hr1_ge2 : 2 ≤ r₁ := hr1 r₁ rest rfl
      have hrest_ne : rest ≠ [] := by intro h; subst h; simp at hlen
      have hrest_sum : 1 ≤ rest.sum := by
        cases rest with
        | nil => exact absurd rfl hrest_ne
        | cons r₂ rest' =>
          have := hpos r₂ (by simp)
          simp only [List.sum_cons]; omega
      have hm3 : 3 ≤ m := by simp only [List.sum_cons] at hsum; omega
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
      have hle_max : ∀ x ∈ r₁ :: rest, x ≤ k + 2 := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxr
        · simp only [List.sum_cons] at hsum; omega
        · have hpair := (List.pairwise_cons.mp hsort).1 x hxr
          simp only [List.sum_cons] at hsum; omega
      have hmem : r₁ :: rest ∈ partitionsDesc (k + 3) (k + 2) :=
        mem_partitionsDesc_of_sorted_sum (r₁ :: rest) (k + 3) (k + 2) hsum hpos hle_max hsort
      rw [F_rec_unfold_foldl]
      have hge_val : ∀ (L : List (List ℕ)) (init : ℕ) (g : List ℕ → ℕ),
          ∀ x ∈ L, g x ≤ L.foldl (fun a y => max a (g y)) init := by
        intro L; induction L with
        | nil => intro _ _ x hx; simp at hx
        | cons y ys ih =>
          intro init g x hx; simp only [List.foldl_cons]
          rcases List.mem_cons.mp hx with rfl | hxs
          · have hstep : ∀ (M : List (List ℕ)) (a : ℕ), a ≤ M.foldl (fun acc z => max acc (g z)) a := by
              intro M; induction M with
              | nil => intro a; exact le_rfl
              | cons z zs ihz =>
                intro a; simp only [List.foldl_cons]
                exact le_trans (le_max_left a (g z)) (ihz (max a (g z)))
            exact le_trans (le_max_right init (g x)) (hstep ys (max init (g x)))
          · exact ih (max init (g y)) g x hxs
      let g : List ℕ → ℕ := fun r =>
        match r with
        | [] => 0
        | a :: _ =>
          if a < 2 ∨ r.length < 2 then 0
          else (r.map (F_rec (ℓ' + 2))).sum +
            ∑ t ∈ Finset.Icc 1 (min (ℓ' + 2) a), F_rec ((ℓ' + 2) / t) (conjPart r t)
      have hfold_eq : ∀ (L : List (List ℕ)) (init : ℕ),
          L.foldl (fun acc r =>
            match r with
            | [] => acc
            | a :: _ =>
              if a < 2 ∨ r.length < 2 then acc
              else max acc ((r.map (F_rec (ℓ' + 2))).sum +
                ∑ t ∈ Finset.Icc 1 (min (ℓ' + 2) a), F_rec ((ℓ' + 2) / t) (conjPart r t))) init =
          L.foldl (fun acc r => max acc (g r)) init := by
        intro L; induction L with
        | nil => intro init; rfl
        | cons y ys ih =>
          intro init; simp only [List.foldl_cons]
          have h1 : (match y with
            | [] => init
            | a :: _ =>
              if a < 2 ∨ y.length < 2 then init
              else max init ((y.map (F_rec (ℓ' + 2))).sum +
                ∑ t ∈ Finset.Icc 1 (min (ℓ' + 2) a), F_rec ((ℓ' + 2) / t) (conjPart y t))) =
            max init (g y) := by
            cases y with
            | nil => simp [g]
            | cons a t => dsimp only [g]; split_ifs <;> simp
          rw [h1, ih]
      rw [hfold_eq]
      have hcond : ¬ (r₁ < 2 ∨ (r₁ :: rest).length < 2) := by omega
      have hg_eq : g (r₁ :: rest) = ((r₁ :: rest).map (F_rec (ℓ' + 2))).sum +
          ∑ t ∈ Finset.Icc 1 (min (ℓ' + 2) r₁), F_rec ((ℓ' + 2) / t) (conjPart (r₁ :: rest) t) := by
        dsimp only [g]; rw [ite_eq_right hcond]
      simpa only [List.headD_cons, ← hg_eq] using hge_val (partitionsDesc (k + 3) (k + 2)) (k + 2) g (r₁ :: rest) hmem

/-! ### 4. Step 1: Coupled and Complementary Splitting Inequalities (eq. (12)) -/

/-- **Theorem 2 (`thm:delta-bl`), Step 1 (Splitting Inequalities)**:
For any finite `S ⊆ V`, subspace `W ≤ V`, and kernel `K ≤ V`, with `X = S.image W.mkQ`,
`S_x = S.filter (W.mkQ · = x)`, `T_t = {x ∈ X | t ≤ (S_x).card}`, and `H = (K ⊔ W).map W.mkQ`:
1. Coupled splitting:
   `Δ_ℓ(S mod K) ≤ ∑ x ∈ X, Δ_ℓ(S_x mod (K ⊓ W)) + ∑ t ∈ Icc 1 (min ℓ max_rx), Δ_{ℓ/t}(T_t mod H)`.
2. Complementary splitting:
   `Δ_ℓ(S mod K) ≤ ∑ x ∈ X, Δ_ℓ(S_x mod (K ⊓ W)) + ℓ * Δ_1(X mod H)`. -/
theorem deltaEll_splitting {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (ℓ : ℕ) (S : Finset V) (W K : Submodule F V) :
    letI := Classical.decEq V
    letI := Classical.decEq (V ⧸ W)
    let X : Finset (V ⧸ W) := S.image W.mkQ
    let Sx : (V ⧸ W) → Finset V := fun x => S.filter (fun p => W.mkQ p = x)
    let H : Submodule F (V ⧸ W) := K.map W.mkQ
    let maxR : ℕ := X.sup (fun x => (Sx x).card)
    (deltaEll ℓ S K ≤
      ∑ x ∈ X, deltaEll ℓ (Sx x) (K ⊓ W) +
      ∑ t ∈ Finset.Icc 1 (min ℓ maxR), deltaEll (ℓ / t) (X.filter fun x => t ≤ (Sx x).card) H) ∧
    (deltaEll ℓ S K ≤
      ∑ x ∈ X, deltaEll ℓ (Sx x) (K ⊓ W) + ℓ * deltaEll 1 X H) := by
  classical
  intro X Sx H maxR
  -- Helper: projection map π : (V ⧸ K) →ₗ[F] ((V ⧸ W) ⧸ H) sending [v]_K ↦ [[v]_W]_H
  let π : (V ⧸ K) →ₗ[F] ((V ⧸ W) ⧸ H) :=
    Submodule.liftQ K (H.mkQ.comp W.mkQ : V →ₗ[F] ((V ⧸ W) ⧸ H)) (by
      intro v hv
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_map_of_mem hv)
  have hπ_mk : ∀ v : V, π (K.mkQ v) = H.mkQ (W.mkQ v) := fun v => rfl
  -- First prove the raw splitting bound for any T ⊆ S.image K.mkQ with T.card ≤ ℓ
  have hraw : ∀ T : Finset (V ⧸ K), T ⊆ S.image K.mkQ → T.card ≤ ℓ →
      ∑ q ∈ T, (fiberCard S K q - 1) ≤
        ∑ x ∈ X, deltaEll ℓ (Sx x) (K ⊓ W) +
        ∑ t ∈ Finset.Icc 1 (min ℓ maxR),
          ∑ c ∈ (T.image π).filter (fun c => t ≤ (T.filter fun q => π q = c).card),
            (((X.filter fun x => H.mkQ x = c ∧ t ≤ (Sx x).card).card) - 1) := by
    intro T hT_sub hT_card
    let C_set : Finset ((V ⧸ W) ⧸ H) := T.image π
    let Tc : ((V ⧸ W) ⧸ H) → Finset (V ⧸ K) := fun c => T.filter fun q => π q = c
    let Xc : ((V ⧸ W) ⧸ H) → Finset (V ⧸ W) := fun c => X.filter fun x => H.mkQ x = c
    -- Group LHS by c ∈ C_set
    have hgroup : ∑ q ∈ T, (fiberCard S K q - 1) =
        ∑ c ∈ C_set, ∑ q ∈ Tc c, (fiberCard S K q - 1) := by
      rw [Finset.sum_fiberwise_of_maps_to (g := π) (fun q hq => Finset.mem_image_of_mem π hq)]
    -- For each c ∈ C_set, bound ∑ q ∈ Tc c, (fiberCard S K q - 1)
    have hclass : ∀ c ∈ C_set,
        ∑ q ∈ Tc c, (fiberCard S K q - 1) ≤
          ∑ x ∈ Xc c, deltaEll ℓ (Sx x) (K ⊓ W) +
          ∑ t ∈ Finset.Icc 1 (min ℓ maxR),
            if t ≤ (Tc c).card then ((X.filter fun x => H.mkQ x = c ∧ t ≤ (Sx x).card).card - 1) else 0 := by
      intro c hc
      let kC := (Tc c).card
      have hkC_le_ℓ : kC ≤ ℓ := le_trans (Finset.card_le_card (Finset.filter_subset _ _)) hT_card
      -- For each q ∈ Tc c, S ∩ q = ⋃_{x ∈ Xc c} (Sx x ∩ q) (disjoint union)
      have hfib_eq : ∀ q ∈ Tc c,
          fiberCard S K q = ∑ x ∈ Xc c, (Sx x |>.filter fun p => K.mkQ p = q).card := by
        intro q hq
        unfold fiberCard
        rw [Finset.card_eq_sum_card_fiberwise (f := W.mkQ) (t := Xc c) (fun p hp => by
          rcases Finset.mem_filter.mp hp with ⟨hpS, hpq⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem W.mkQ hpS, ?_⟩
          rw [← hπ_mk p, hpq]
          exact (Finset.mem_filter.mp hq).2)]
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 1; ext p; simp only [Sx, Finset.mem_filter]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
      -- For each x ∈ Xc c, the nonempty sets (Sx x ∩ q) for q ∈ Tc c are distinct (K ⊓ W)-cosets of Sx x!
      let A (x : V ⧸ W) : Finset (V ⧸ K) :=
        (Tc c).filter fun q => 1 ≤ (Sx x |>.filter fun p => K.mkQ p = q).card
      have hA_card_le : ∀ x ∈ Xc c, (A x).card ≤ min kC (Sx x).card := by
        intro x _
        refine le_min (Finset.card_le_card (Finset.filter_subset _ _)) ?_
        -- Each q ∈ A x has at least 1 element of Sx x, and fibers are disjoint
        have h1 : (A x).card ≤ ∑ q ∈ A x, (Sx x |>.filter fun p => K.mkQ p = q).card := by
          calc
            (A x).card = ∑ _q ∈ A x, 1 := by simp
            _ ≤ ∑ q ∈ A x, (Sx x |>.filter fun p => K.mkQ p = q).card :=
                Finset.sum_le_sum fun q hq => (Finset.mem_filter.mp hq).2
        have h2 : ∑ q ∈ A x, (Sx x |>.filter fun p => K.mkQ p = q).card ≤ (Sx x).card := by
          rw [← Finset.card_biUnion (fun q₁ _ q₂ _ hne => Finset.disjoint_left.mpr fun p hp1 hp2 =>
            hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2))]
          exact Finset.card_le_card fun p hp => by
            rcases Finset.mem_biUnion.mp hp with ⟨_, _, hpf⟩
            exact (Finset.mem_filter.mp hpf).1
        omega
      have hA_excess : ∀ x ∈ Xc c,
          ∑ q ∈ A x, ((Sx x |>.filter fun p => K.mkQ p = q).card - 1) ≤ deltaEll ℓ (Sx x) (K ⊓ W) := by
        intro x _
        -- Map each q ∈ A x to a (K ⊓ W)-coset of Sx x via a witness p ∈ Sx x with K.mkQ p = q
        have hex : ∀ q ∈ A x, ∃ p ∈ Sx x, K.mkQ p = q := fun q hq => by
          obtain ⟨p, hp⟩ := Finset.card_pos.mp (Finset.mem_filter.mp hq).2
          exact ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
        let φ : A x → V ⧸ (K ⊓ W) := fun q => (K ⊓ W).mkQ (Classical.choose (hex q.val q.property))
        have hφ_inj : Function.Injective φ := by
          intro q₁ q₂ heq
          apply Subtype.ext
          have h1 := Classical.choose_spec (hex q₁.val q₁.property)
          have h2 := Classical.choose_spec (hex q₂.val q₂.property)
          have hsub : Classical.choose (hex q₁.val q₁.property) - Classical.choose (hex q₂.val q₂.property) ∈ K ⊓ W :=
            (Submodule.Quotient.eq (K ⊓ W)).mp heq
          have hK : K.mkQ (Classical.choose (hex q₁.val q₁.property)) =
              K.mkQ (Classical.choose (hex q₂.val q₂.property)) :=
            (Submodule.Quotient.eq K).mpr hsub.1
          rw [← h1.2, ← h2.2, hK]
        let U : Finset (V ⧸ (K ⊓ W)) := Finset.univ.image φ
        have hU_sub : U ⊆ (Sx x).image (K ⊓ W).mkQ := by
          intro u hu
          rcases Finset.mem_image.mp hu with ⟨q, _, rfl⟩
          exact Finset.mem_image_of_mem _ (Classical.choose_spec (hex q.val q.property)).1
        have hU_card : U.card ≤ ℓ := by
          rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_coe]
          exact le_trans (Finset.card_le_card (Finset.filter_subset _ _)) hkC_le_ℓ
        have hfib_eq_KW : ∀ q : A x,
            (Sx x |>.filter fun p => K.mkQ p = q.val).card = fiberCard (Sx x) (K ⊓ W) (φ q) := by
          intro q
          unfold fiberCard
          congr 1; ext p
          simp only [Finset.mem_filter, and_congr_right_iff]
          intro hp
          have hq := Classical.choose_spec (hex q.val q.property)
          constructor
          · intro hpq
            apply (Submodule.Quotient.eq (K ⊓ W)).mpr
            refine ⟨(Submodule.Quotient.eq K).mp (by simpa [Submodule.mkQ_apply] using hpq.trans hq.2.symm),
              (Submodule.Quotient.eq W).mp ?_⟩
            have h1 := (Finset.mem_filter.mp hp).2
            have h2 := (Finset.mem_filter.mp hq.1).2
            simpa [Submodule.mkQ_apply] using h1.trans h2.symm
          · intro hpKW
            have hsub := (Submodule.Quotient.eq (K ⊓ W)).mp hpKW
            rw [← hq.2]
            exact (Submodule.Quotient.eq K).mpr hsub.1
        have hsum_eq : ∑ q ∈ A x, ((Sx x |>.filter fun p => K.mkQ p = q).card - 1) =
            ∑ u ∈ U, (fiberCard (Sx x) (K ⊓ W) u - 1) := by
          rw [← Finset.sum_attach (A x), Finset.sum_image (fun a _ b _ h => hφ_inj h)]
          refine Finset.sum_congr rfl fun q _ => by rw [hfib_eq_KW q]
        rw [hsum_eq]
        exact le_deltaEll_of_subset U hU_sub hU_card
      -- Now use f = (f - 1) + 1_{f ≥ 1} summed over q ∈ Tc c and x ∈ Xc c:
      -- ∑_{q ∈ Tc c} (fiberCard S K q - 1) + kC = ∑_{q ∈ Tc c} fiberCard S K q
      --   = ∑_{x ∈ Xc c} ∑_{q ∈ A x} ((f_{x,q} - 1) + 1)
      --   = ∑_{x ∈ Xc c} ∑_{q ∈ A x} (f_{x,q} - 1) + ∑_{x ∈ Xc c} (A x).card
      have htot_eq : ∑ q ∈ Tc c, (fiberCard S K q - 1) + kC =
          ∑ x ∈ Xc c, ∑ q ∈ A x, ((Sx x |>.filter fun p => K.mkQ p = q).card - 1) +
          ∑ x ∈ Xc c, (A x).card := by
        have hL : ∑ q ∈ Tc c, (fiberCard S K q - 1) + kC = ∑ q ∈ Tc c, fiberCard S K q := by
          have hpos_q : ∀ q ∈ Tc c, 1 ≤ fiberCard S K q := fun q hq =>
            fiberCard_pos (hT_sub (Finset.mem_filter.mp hq).1)
          have h1 : ∑ q ∈ Tc c, (fiberCard S K q - 1) + ∑ _q ∈ Tc c, 1 = ∑ q ∈ Tc c, fiberCard S K q := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun q hq => Nat.sub_add_cancel (hpos_q q hq)
          simpa [kC] using h1
        rw [hL]
        calc
          ∑ q ∈ Tc c, fiberCard S K q
              = ∑ q ∈ Tc c, ∑ x ∈ Xc c, (Sx x |>.filter fun p => K.mkQ p = q).card :=
                Finset.sum_congr rfl hfib_eq
          _ = ∑ x ∈ Xc c, ∑ q ∈ Tc c, (Sx x |>.filter fun p => K.mkQ p = q).card := Finset.sum_comm
          _ = ∑ x ∈ Xc c, (∑ q ∈ A x, ((Sx x |>.filter fun p => K.mkQ p = q).card - 1) + (A x).card) := by
                refine Finset.sum_congr rfl fun x _ => ?_
                have hfilt : ∑ q ∈ Tc c, (Sx x |>.filter fun p => K.mkQ p = q).card =
                    ∑ q ∈ A x, (Sx x |>.filter fun p => K.mkQ p = q).card := by
                  symm
                  apply Finset.sum_subset (Finset.filter_subset _ _)
                  intro q hq hnA
                  have : ¬ 1 ≤ (Sx x |>.filter fun p => K.mkQ p = q).card :=
                    fun h => hnA (Finset.mem_filter.mpr ⟨hq, h⟩)
                  omega
                rw [hfilt]
                have h1 : ∑ q ∈ A x, ((Sx x |>.filter fun p => K.mkQ p = q).card - 1) + ∑ _q ∈ A x, 1 =
                    ∑ q ∈ A x, (Sx x |>.filter fun p => K.mkQ p = q).card := by
                  rw [← Finset.sum_add_distrib]
                  exact Finset.sum_congr rfl fun q hq => Nat.sub_add_cancel (Finset.mem_filter.mp hq).2
                simpa using h1.symm
          _ = _ := Finset.sum_add_distrib
      -- Bound ∑_{x ∈ Xc c} (A x).card - kC via double counting over t ∈ Icc 1 (min ℓ maxR)
      have hAc_bound : ∑ x ∈ Xc c, (A x).card ≤
          kC + ∑ t ∈ Finset.Icc 1 (min ℓ maxR),
            if t ≤ kC then ((X.filter fun x => H.mkQ x = c ∧ t ≤ (Sx x).card).card - 1) else 0 := by
        -- For each x ∈ Xc c, (A x).card ≤ min kC (Sx x).card = ∑_{t ∈ Icc 1 (min ℓ maxR)} [t ≤ kC ∧ t ≤ (Sx x).card]
        have hstep1 : ∑ x ∈ Xc c, (A x).card ≤
            ∑ t ∈ Finset.Icc 1 (min ℓ maxR),
              if t ≤ kC then (X.filter fun x => H.mkQ x = c ∧ t ≤ (Sx x).card).card else 0 := by
          calc
            ∑ x ∈ Xc c, (A x).card
                ≤ ∑ x ∈ Xc c, min kC (Sx x).card := Finset.sum_le_sum hA_card_le
            _ = ∑ x ∈ Xc c, ∑ t ∈ Finset.Icc 1 (min ℓ maxR),
                  if t ≤ kC ∧ t ≤ (Sx x).card then 1 else 0 := by
                  refine Finset.sum_congr rfl fun x hx => ?_
                  have hxX : x ∈ X := (Finset.mem_filter.mp hx).1
                  have hle_maxR : (Sx x).card ≤ maxR := Finset.le_sup (f := fun y => (Sx y).card) hxX
                  have hmin_le : min kC (Sx x).card ≤ min ℓ maxR := min_le_min hkC_le_ℓ hle_maxR
                  rw [← Finset.card_filter]
                  have hfeq : (Finset.Icc 1 (min ℓ maxR)).filter (fun t => t ≤ kC ∧ t ≤ (Sx x).card) =
                      Finset.Icc 1 (min kC (Sx x).card) := by
                    ext t; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
                  rw [hfeq, Nat.card_Icc]; omega
            _ = ∑ t ∈ Finset.Icc 1 (min ℓ maxR),
                  ∑ x ∈ Xc c, if t ≤ kC ∧ t ≤ (Sx x).card then 1 else 0 := Finset.sum_comm
            _ = ∑ t ∈ Finset.Icc 1 (min ℓ maxR),
                  if t ≤ kC then (X.filter fun x => H.mkQ x = c ∧ t ≤ (Sx x).card).card else 0 := by
                  refine Finset.sum_congr rfl fun t _ => ?_
                  by_cases ht : t ≤ kC
                  · rw [ite_eq_left ht]
                    simp only [ht, true_and, Finset.sum_boole, Nat.cast_id]
                    congr 1; ext x; simp only [Xc, Finset.mem_filter]; tauto
                  · rw [ite_eq_right ht]
                    simp [ht]
        -- Each term with t ≤ kC satisfies card ≤ 1 + (card - 1), and there are ≤ kC such terms t ∈ Icc 1 (min ℓ maxR)
        have hstep2 : (∑ t ∈ Finset.Icc 1 (min ℓ maxR),
              if t ≤ kC then (X.filter fun x => H.mkQ x = c ∧ t ≤ (Sx x).card).card else 0) ≤
            (∑ t ∈ Finset.Icc 1 (min ℓ maxR), if t ≤ kC then 1 else 0) +
            ∑ t ∈ Finset.Icc 1 (min ℓ maxR),
              if t ≤ kC then ((X.filter fun x => H.mkQ x = c ∧ t ≤ (Sx x).card).card - 1) else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun t _ => ?_
          split_ifs <;> omega
        have hstep3 : (∑ t ∈ Finset.Icc 1 (min ℓ maxR), if t ≤ kC then 1 else 0) ≤ kC := by
          rw [Finset.sum_boole, Nat.cast_id]
          have hsub : (Finset.Icc 1 (min ℓ maxR)).filter (fun t => t ≤ kC) ⊆ Finset.Icc 1 kC := by
            intro t ht; simp only [Finset.mem_filter, Finset.mem_Icc] at ht ⊢; omega
          have hcard := Finset.card_le_card hsub
          rw [Nat.card_Icc] at hcard; omega
        omega
      have hsum_A_ex : ∑ x ∈ Xc c, ∑ q ∈ A x, ((Sx x |>.filter fun p => K.mkQ p = q).card - 1) ≤
          ∑ x ∈ Xc c, deltaEll ℓ (Sx x) (K ⊓ W) := Finset.sum_le_sum hA_excess
      dsimp only [kC] at *
      omega
    -- Sum hclass over c ∈ C_set
    rw [hgroup]
    calc
      ∑ c ∈ C_set, ∑ q ∈ Tc c, (fiberCard S K q - 1)
          ≤ ∑ c ∈ C_set, (∑ x ∈ Xc c, deltaEll ℓ (Sx x) (K ⊓ W) +
              ∑ t ∈ Finset.Icc 1 (min ℓ maxR),
                if t ≤ (Tc c).card then ((X.filter fun x => H.mkQ x = c ∧ t ≤ (Sx x).card).card - 1) else 0) :=
            Finset.sum_le_sum hclass
      _ = (∑ c ∈ C_set, ∑ x ∈ Xc c, deltaEll ℓ (Sx x) (K ⊓ W)) +
          ∑ t ∈ Finset.Icc 1 (min ℓ maxR),
            ∑ c ∈ C_set, if t ≤ (Tc c).card then ((X.filter fun x => H.mkQ x = c ∧ t ≤ (Sx x).card).card - 1) else 0 := by
            rw [Finset.sum_add_distrib, Finset.sum_comm]
      _ ≤ (∑ x ∈ X, deltaEll ℓ (Sx x) (K ⊓ W)) +
          ∑ t ∈ Finset.Icc 1 (min ℓ maxR),
            ∑ c ∈ C_set.filter (fun c => t ≤ (Tc c).card),
              ((X.filter fun x => H.mkQ x = c ∧ t ≤ (Sx x).card).card - 1) := by
            apply Nat.add_le_add
            · rw [← Finset.sum_biUnion (fun c₁ _ c₂ _ hne => Finset.disjoint_left.mpr fun x hx1 hx2 =>
                hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2))]
              exact Finset.sum_le_sum_of_subset (fun x hx => by
                rcases Finset.mem_biUnion.mp hx with ⟨_, _, hxf⟩
                exact (Finset.mem_filter.mp hxf).1)
            · refine Finset.sum_le_sum fun t _ => ?_
              rw [Finset.sum_filter]
  -- Deduce both (1) coupled and (2) complementary bounds from hraw
  constructor
  · -- Part 1: Coupled splitting
    rw [deltaEll_le_iff]
    intro T hT_sub hT_card
    refine le_trans (hraw T hT_sub hT_card) (Nat.add_le_add_left (Finset.sum_le_sum fun t ht => ?_) _)
    have ht_pos : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    let Tt : Finset (V ⧸ W) := X.filter fun x => t ≤ (Sx x).card
    let C_t : Finset ((V ⧸ W) ⧸ H) :=
      ((T.image π).filter fun c => t ≤ (T.filter fun q => π q = c).card).filter fun c => c ∈ Tt.image H.mkQ
    have hCt_card : C_t.card ≤ ℓ / t := by
      have hmul : t * C_t.card ≤ T.card := by
        calc
          t * C_t.card = ∑ _c ∈ C_t, t := by simp [mul_comm]
          _ ≤ ∑ c ∈ C_t, (T.filter fun q => π q = c).card :=
              Finset.sum_le_sum fun c hc => (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2
          _ ≤ ∑ c ∈ T.image π, (T.filter fun q => π q = c).card :=
              Finset.sum_le_sum_of_subset (fun c hc => (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1)
          _ = T.card := (Finset.card_eq_sum_card_fiberwise (f := π) (t := T.image π)
              (fun q hq => Finset.mem_image_of_mem π hq)).symm
      rw [Nat.le_div_iff_mul_le (by omega : 0 < t), Nat.mul_comm]
      exact le_trans hmul hT_card
    have hCt_sub : C_t ⊆ Tt.image H.mkQ := fun c hc => (Finset.mem_filter.mp hc).2
    have hsum_eq : ∑ c ∈ (T.image π).filter (fun c => t ≤ (T.filter fun q => π q = c).card),
        ((X.filter fun x => H.mkQ x = c ∧ t ≤ (Sx x).card).card - 1) =
        ∑ c ∈ C_t, (fiberCard Tt H c - 1) := by
      symm
      have hsub := Finset.filter_subset (fun c => c ∈ Tt.image H.mkQ)
        ((T.image π).filter fun c => t ≤ (T.filter fun q => π q = c).card)
      have hcongr : ∑ c ∈ C_t, (fiberCard Tt H c - 1) =
          ∑ c ∈ C_t, ((X.filter fun x => H.mkQ x = c ∧ t ≤ (Sx x).card).card - 1) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        unfold fiberCard; congr 2; ext x; simp only [Tt, Finset.mem_filter]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h3, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
      rw [hcongr]
      apply Finset.sum_subset hsub
      intro c hc hnCt
      have hnot : c ∉ Tt.image H.mkQ := fun h => hnCt (Finset.mem_filter.mpr ⟨hc, h⟩)
      have hemp : (X.filter fun x => H.mkQ x = c ∧ t ≤ (Sx x).card) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxX, hxc, hxt⟩
        exact hnot (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxX, hxt⟩, hxc⟩)
      simp only [Submodule.mkQ_apply] at hemp
      simp [hemp]
    rw [hsum_eq]
    exact le_deltaEll_of_subset C_t hCt_sub hCt_card
  · -- Part 2: Complementary splitting
    rw [deltaEll_le_iff]
    intro T hT_sub hT_card
    refine le_trans (hraw T hT_sub hT_card) (Nat.add_le_add_left ?_ _)
    -- Every term ((X.filter (H.mkQ x = c ∧ t ≤ ...)).card - 1) ≤ deltaEll 1 X H
    have hterm : ∀ c ∈ T.image π, ∀ t : ℕ,
        ((X.filter fun x => H.mkQ x = c ∧ t ≤ (Sx x).card).card - 1) ≤ deltaEll 1 X H := by
      intro c hc t
      by_cases hcX : c ∈ X.image H.mkQ
      · have hle : (X.filter fun x => H.mkQ x = c ∧ t ≤ (Sx x).card).card ≤ fiberCard X H c := by
          unfold fiberCard
          exact Finset.card_le_card fun x hx => by
            rcases Finset.mem_filter.mp hx with ⟨hxX, hxc, _⟩
            exact Finset.mem_filter.mpr ⟨hxX, hxc⟩
        have h1 := le_deltaEll_of_subset (ℓ := 1) (S := X) (K := H) {c}
          (Finset.singleton_subset_iff.mpr hcX) (by simp)
        simp only [Finset.sum_singleton] at h1
        omega
      · have hemp : (X.filter fun x => H.mkQ x = c ∧ t ≤ (Sx x).card) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxX, hxc, _⟩
          exact hcX (Finset.mem_image.mpr ⟨x, hxX, hxc⟩)
        simp only [Submodule.mkQ_apply] at hemp
        simp [hemp]
    calc
      ∑ t ∈ Finset.Icc 1 (min ℓ maxR),
          ∑ c ∈ (T.image π).filter (fun c => t ≤ (T.filter fun q => π q = c).card),
            ((X.filter fun x => H.mkQ x = c ∧ t ≤ (Sx x).card).card - 1)
          ≤ ∑ t ∈ Finset.Icc 1 (min ℓ maxR),
              ∑ _c ∈ (T.image π).filter (fun c => t ≤ (T.filter fun q => π q = c).card),
                deltaEll 1 X H :=
            Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun c hc =>
              hterm c (Finset.mem_filter.mp hc).1 t
      _ = (∑ t ∈ Finset.Icc 1 (min ℓ maxR),
            ((T.image π).filter fun c => t ≤ (T.filter fun q => π q = c).card).card) *
          deltaEll 1 X H := by
            simp only [Finset.sum_const, smul_eq_mul, Finset.sum_mul]
      _ ≤ ℓ * deltaEll 1 X H := by
            apply Nat.mul_le_mul_right
            -- ∑_{t ∈ Icc 1 (min ℓ maxR)} |{c | t ≤ k_c}| ≤ ∑_c k_c = T.card ≤ ℓ
            have h1 : ∑ t ∈ Finset.Icc 1 (min ℓ maxR),
                ((T.image π).filter fun c => t ≤ (T.filter fun q => π q = c).card).card ≤
                ∑ c ∈ T.image π, (T.filter fun q => π q = c).card := by
              simp_rw [Finset.card_filter]
              rw [Finset.sum_comm]
              refine Finset.sum_le_sum fun c _ => ?_
              rw [Finset.sum_boole, Nat.cast_id]
              have hsub : (Finset.Icc 1 (min ℓ maxR)).filter
                  (fun t => t ≤ ∑ i ∈ T, if π i = c then 1 else 0) ⊆
                  Finset.Icc 1 (∑ i ∈ T, if π i = c then 1 else 0) := by
                intro t ht; simp only [Finset.mem_filter, Finset.mem_Icc] at ht ⊢; omega
              have hcard := Finset.card_le_card hsub
              rw [Nat.card_Icc] at hcard
              simp only [Finset.sum_boole, Nat.cast_id] at hcard ⊢
              omega
            rw [← Finset.card_eq_sum_card_fiberwise (f := π) (t := T.image π)
              (fun q hq => Finset.mem_image_of_mem π hq)] at h1
            exact le_trans h1 hT_card

/-! ### 5. Step 2: Tight-Subspace / Single-Weight Reduction Over Arbitrary Fields -/

/-- **Elementary BL Vertex Perturbation Lemma**:
Over an arbitrary field `F`, given any BL-feasible system `(K_i, w_i)_{i ∈ Fin N}` on `V` and
nonnegative scores `c : Fin N → ℝ` with `K i = ⊥ → c i = 0`, there exists a BL-feasible weight
vector `w'` with `∑ i, w i * c i ≤ ∑ i, w' i * c i` such that EITHER:
- (single-weight) there is at most one `i₀` with `w' i₀ > 0` and `K i₀ ≠ ⊥` (so `∑ w' i * c i ≤ max_i c i`), OR
- (tight proper subspace) there exists a nonzero proper subspace `W : Submodule F V` (`W ≠ ⊥`, `W ≠ ⊤`)
  such that `∑ i, w' i * finrank F ↥(K i ⊓ W) = finrank F W`. -/
theorem bl_max_tight_or_single {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {N : ℕ}
    (K : Fin N → Submodule F V) (w : Fin N → ℝ) (hBL : BLFeasible K w)
    (c : Fin N → ℝ) (hc_nonneg : ∀ i, 0 ≤ c i) (hc_bot : ∀ i, K i = ⊥ → c i = 0) :
    ∃ w' : Fin N → ℝ, BLFeasible K w' ∧
      ∑ i : Fin N, w i * c i ≤ ∑ i : Fin N, w' i * c i ∧
      ((∀ i, w' i ≤ 1) ∧ (Finset.univ.filter fun i => 0 < w' i).card ≤ 1 ∨
       ∃ W : Submodule F V, W ≠ ⊥ ∧ W ≠ ⊤ ∧
         ∑ i : Fin N, w' i * (finrank F ↥(K i ⊓ W) : ℝ) = (finrank F W : ℝ)) := by
  classical
  -- First zero out weights where K i = ⊥ without changing BL feasibility or objective
  let w0 : Fin N → ℝ := fun i => if K i = ⊥ then 0 else w i
  have hw0_BL : BLFeasible K w0 := by
    refine ⟨fun i => by dsimp only [w0]; split_ifs; exact le_rfl; exact hBL.1 i, fun U => ?_⟩
    calc
      ∑ i : Fin N, w0 i * (finrank F ↥(K i ⊓ U) : ℝ)
          = ∑ i : Fin N, w i * (finrank F ↥(K i ⊓ U) : ℝ) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp only [w0]; split_ifs with h
            · simp [h]
            · rfl
      _ ≤ (finrank F U : ℝ) := hBL.2 U
  have hw0_obj : ∑ i : Fin N, w i * c i = ∑ i : Fin N, w0 i * c i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [w0]; split_ifs with h
    · simp [hc_bot i h]
    · rfl
  have hw0_nz : ∀ i, 0 < w0 i → K i ≠ ⊥ := fun i hi hbot => by
    simp [w0, hbot] at hi
  -- Strong induction on the number of positive weights
  suffices hind : ∀ m : ℕ, ∀ u : Fin N → ℝ,
      BLFeasible K u → (∀ i, 0 < u i → K i ≠ ⊥) →
      (Finset.univ.filter fun i => 0 < u i).card = m →
      ∃ w' : Fin N → ℝ, BLFeasible K w' ∧
        ∑ i : Fin N, u i * c i ≤ ∑ i : Fin N, w' i * c i ∧
        ((∀ i, w' i ≤ 1) ∧ (Finset.univ.filter fun i => 0 < w' i).card ≤ 1 ∨
         ∃ W : Submodule F V, W ≠ ⊥ ∧ W ≠ ⊤ ∧
           ∑ i : Fin N, w' i * (finrank F ↥(K i ⊓ W) : ℝ) = (finrank F W : ℝ)) by
    obtain ⟨w', hBL', hobj', hdisj⟩ := hind _ w0 hw0_BL hw0_nz rfl
    exact ⟨w', hBL', hw0_obj ▸ hobj', hdisj⟩
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro u huBL hunz hcard
    -- Check if there is already a tight nonzero proper subspace
    by_cases htight : ∃ W : Submodule F V, W ≠ ⊥ ∧ W ≠ ⊤ ∧
        ∑ i : Fin N, u i * (finrank F ↥(K i ⊓ W) : ℝ) = (finrank F W : ℝ)
    · exact ⟨u, huBL, le_rfl, Or.inr htight⟩
    -- Check if m ≤ 1
    by_cases hm1 : m ≤ 1
    · refine ⟨u, huBL, le_rfl, Or.inl ⟨fun i => ?_, by omega⟩⟩
      by_cases hui : 0 < u i
      · have hKi : K i ≠ ⊥ := hunz i hui
        have hpos : (0 : ℝ) < (finrank F (K i) : ℝ) := by
          have : 0 < finrank F (K i) := Nat.pos_of_ne_zero (fun h => hKi (Submodule.finrank_eq_zero.mp h))
          exact_mod_cast this
        have hle := huBL.2 (K i)
        have hterm : u i * (finrank F (K i) : ℝ) ≤ ∑ j : Fin N, u j * (finrank F ↥(K j ⊓ K i) : ℝ) := by
          have hsub := Finset.single_le_sum
            (f := fun j => u j * (finrank F ↥(K j ⊓ K i) : ℝ))
            (fun j _ => mul_nonneg (huBL.1 j) (Nat.cast_nonneg _)) (Finset.mem_univ i)
          rwa [inf_idem] at hsub
        nlinarith
      · linarith
    -- Now m ≥ 2 and no nonzero proper subspace is tight: pick two distinct positive indices i₁, i₂
    have hm2 : 2 ≤ (Finset.univ.filter fun i => 0 < u i).card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter fun i => 0 < u i).card)
    have hua : 0 < u a := (Finset.mem_filter.mp ha).2
    have hub : 0 < u b := (Finset.mem_filter.mp hb).2
    let da : ℝ := (finrank F (K a) : ℝ)
    let db : ℝ := (finrank F (K b) : ℝ)
    have hda_pos : 0 < da := by
      have : 0 < finrank F (K a) := Nat.pos_of_ne_zero (fun h => hunz a hua (Submodule.finrank_eq_zero.mp h))
      dsimp only [da]; exact_mod_cast this
    have hdb_pos : 0 < db := by
      have : 0 < finrank F (K b) := Nat.pos_of_ne_zero (fun h => hunz b hub (Submodule.finrank_eq_zero.mp h))
      dsimp only [db]; exact_mod_cast this
    -- Order (i₁, i₂) so that d₂ * c i₁ - d₁ * c i₂ ≥ 0
    let i₁ : Fin N := if db * c a ≥ da * c b then a else b
    let i₂ : Fin N := if db * c a ≥ da * c b then b else a
    have hi_ne : i₁ ≠ i₂ := by dsimp only [i₁, i₂]; split_ifs; exact hab; exact hab.symm
    have hi1_pos : 0 < u i₁ := by dsimp only [i₁]; split_ifs; exact hua; exact hub
    have hi2_pos : 0 < u i₂ := by dsimp only [i₂]; split_ifs; exact hub; exact hua
    let d₁ : ℝ := (finrank F (K i₁) : ℝ)
    let d₂ : ℝ := (finrank F (K i₂) : ℝ)
    have hd1_pos : 0 < d₁ := by
      by_cases h : db * c a ≥ da * c b
      · have hi1 : i₁ = a := ite_eq_left h
        dsimp only [d₁]; rw [hi1]; exact hda_pos
      · have hi1 : i₁ = b := ite_eq_right h
        dsimp only [d₁]; rw [hi1]; exact hdb_pos
    have hd2_pos : 0 < d₂ := by
      by_cases h : db * c a ≥ da * c b
      · have hi2 : i₂ = b := ite_eq_left h
        dsimp only [d₂]; rw [hi2]; exact hdb_pos
      · have hi2 : i₂ = a := ite_eq_right h
        dsimp only [d₂]; rw [hi2]; exact hda_pos
    have hobj_slope : 0 ≤ d₂ * c i₁ - d₁ * c i₂ := by
      by_cases h : db * c a ≥ da * c b
      · have hi1 : i₁ = a := ite_eq_left h
        have hi2 : i₂ = b := ite_eq_left h
        dsimp only [d₁, d₂]; rw [hi1, hi2]; dsimp only [da, db] at h; linarith
      · have hi1 : i₁ = b := ite_eq_right h
        have hi2 : i₂ = a := ite_eq_right h
        push Not at h
        dsimp only [d₁, d₂]; rw [hi1, hi2]; dsimp only [da, db] at h; linarith
    -- Map every subspace U to its finite dimension tuple in (Fin (dim V + 1) × Fin (dim V + 1) × Fin (dim V + 1))?
    -- Actually, we only need the tuple (dim(K i₁ ⊓ U), dim(K i₂ ⊓ U), dim U, ∑_i u i * dim(K i ⊓ U)) —
    -- Wait: u is fixed, so (dim(K 0 ⊓ U), ..., dim(K (N-1) ⊓ U), dim U) determines EVERYTHING!
    let dv := finrank F V
    let tup (U : Submodule F V) : (Fin N → Fin (dv + 1)) × Fin (dv + 1) :=
      (fun i => ⟨finrank F ↥(K i ⊓ U), Nat.lt_succ_of_le (Submodule.finrank_le _)⟩,
       ⟨finrank F U, Nat.lt_succ_of_le (Submodule.finrank_le _)⟩)
    -- Finite set of realized tuples of nonzero proper subspaces with positive slope
    let T_prop : Finset ((Fin N → Fin (dv + 1)) × Fin (dv + 1)) :=
      Finset.univ.filter fun τ =>
        (∃ U : Submodule F V, U ≠ ⊥ ∧ U ≠ ⊤ ∧ tup U = τ) ∧
        0 < d₂ * ((τ.1 i₁).val : ℝ) - d₁ * ((τ.1 i₂).val : ℝ)
    let ratio (τ : (Fin N → Fin (dv + 1)) × Fin (dv + 1)) : ℝ :=
      ((τ.2.val : ℝ) - ∑ i : Fin N, u i * ((τ.1 i).val : ℝ)) /
        (d₂ * ((τ.1 i₁).val : ℝ) - d₁ * ((τ.1 i₂).val : ℝ))
    let t_zero : ℝ := u i₂ / d₁
    have ht_zero_pos : 0 < t_zero := div_pos hi2_pos hd1_pos
    have hratio_pos : ∀ τ ∈ T_prop, 0 < ratio τ := by
      intro τ hτ
      rcases Finset.mem_filter.mp hτ with ⟨_, ⟨U, hUbot, hUtop, hUeq⟩, hslope⟩
      have hne_tight : ∑ i : Fin N, u i * (finrank F ↥(K i ⊓ U) : ℝ) ≠ (finrank F U : ℝ) :=
        fun heq => htight ⟨U, hUbot, hUtop, heq⟩
      have hlt_tight : ∑ i : Fin N, u i * (finrank F ↥(K i ⊓ U) : ℝ) < (finrank F U : ℝ) :=
        lt_of_le_of_ne (huBL.2 U) hne_tight
      have hnum : 0 < (τ.2.val : ℝ) - ∑ i : Fin N, u i * ((τ.1 i).val : ℝ) := by
        rw [← hUeq]; dsimp only [tup]; linarith
      exact div_pos hnum hslope
    -- Take t* = min of {t_zero} ∪ {ratio τ | τ ∈ T_prop}
    let cand : Finset ℝ := insert t_zero (T_prop.image ratio)
    have hcand_ne : cand.Nonempty := Finset.insert_nonempty _ _
    let tstar : ℝ := cand.min' hcand_ne
    have htstar_mem : tstar ∈ cand := Finset.min'_mem cand hcand_ne
    have htstar_le_zero : tstar ≤ t_zero := Finset.min'_le cand t_zero (Finset.mem_insert_self _ _)
    have htstar_le_ratio : ∀ τ ∈ T_prop, tstar ≤ ratio τ := fun τ hτ =>
      Finset.min'_le cand (ratio τ) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ratio hτ))
    have htstar_pos : 0 < tstar := by
      rcases Finset.mem_insert.mp htstar_mem with heq | himg
      · rw [heq]; exact ht_zero_pos
      · rcases Finset.mem_image.mp himg with ⟨τ, hτ, heq⟩
        rw [← heq]; exact hratio_pos τ hτ
    -- Define perturbed weights u'
    let u' : Fin N → ℝ := fun i =>
      if i = i₁ then u i₁ + tstar * d₂
      else if i = i₂ then u i₂ - tstar * d₁
      else u i
    have hu'_nonneg : ∀ i, 0 ≤ u' i := by
      intro i
      dsimp only [u']
      split_ifs with h1 h2
      · linarith [mul_pos htstar_pos hd2_pos]
      · have : tstar * d₁ ≤ u i₂ := (le_div_iff₀ hd1_pos).mp htstar_le_zero
        linarith
      · exact huBL.1 i
    have hu'_sum_change : ∀ (f : Fin N → ℝ),
        ∑ i : Fin N, u' i * f i = (∑ i : Fin N, u i * f i) + tstar * (d₂ * f i₁ - d₁ * f i₂) := by
      intro f
      have hdiff : ∑ i : Fin N, (u' i - u i) * f i = tstar * (d₂ * f i₁ - d₁ * f i₂) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
        have hi2_mem : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hi_ne.symm, Finset.mem_univ i₂⟩
        rw [← Finset.add_sum_erase _ _ hi2_mem]
        have hrest : ∑ i ∈ (Finset.univ.erase i₁).erase i₂, (u' i - u i) * f i = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have h2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
          have h1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [u', h1, h2]
        rw [hrest, add_zero]
        dsimp only [u']
        rw [ite_eq_left rfl, ite_eq_right hi_ne.symm, ite_eq_left rfl]
        ring
      have hsplit : ∑ i : Fin N, u' i * f i - ∑ i : Fin N, u i * f i =
          ∑ i : Fin N, (u' i - u i) * f i := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      linarith
    have hu'_BL : BLFeasible K u' := by
      refine ⟨hu'_nonneg, fun U => ?_⟩
      rw [hu'_sum_change (fun i => (finrank F ↥(K i ⊓ U) : ℝ))]
      by_cases hbot : U = ⊥
      · subst hbot
        have hbot0 : ∀ i, finrank F ↥(K i ⊓ ⊥) = 0 := fun i => by rw [inf_bot_eq, finrank_bot]
        simp [hbot0]
      by_cases htop : U = ⊤
      · subst htop
        have htop_eq : ∀ i, finrank F ↥(K i ⊓ ⊤) = finrank F (K i) := fun i => by rw [inf_top_eq]
        simp_rw [htop_eq]
        have hzero : d₂ * (finrank F (K i₁) : ℝ) - d₁ * (finrank F (K i₂) : ℝ) = 0 := by
          dsimp only [d₁, d₂]; ring
        rw [hzero, mul_zero, add_zero]
        have htop_bl := huBL.2 ⊤
        simp_rw [htop_eq] at htop_bl
        exact htop_bl
      -- Proper nonzero U
      by_cases hslope : 0 < d₂ * (finrank F ↥(K i₁ ⊓ U) : ℝ) - d₁ * (finrank F ↥(K i₂ ⊓ U) : ℝ)
      · have hτ : tup U ∈ T_prop := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨U, hbot, htop, rfl⟩, hslope⟩
        have hle := htstar_le_ratio (tup U) hτ
        dsimp only [ratio, tup] at hle
        have hmul := (le_div_iff₀ hslope).mp hle
        linarith
      · push Not at hslope
        have hle0 : tstar * (d₂ * (finrank F ↥(K i₁ ⊓ U) : ℝ) - d₁ * (finrank F ↥(K i₂ ⊓ U) : ℝ)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (le_of_lt htstar_pos) hslope
        linarith [huBL.2 U]
    have hu'_obj : ∑ i : Fin N, u i * c i ≤ ∑ i : Fin N, u' i * c i := by
      rw [hu'_sum_change c]
      linarith [mul_nonneg (le_of_lt htstar_pos) hobj_slope]
    -- Case split on which constraint achieved tstar
    rcases Finset.mem_insert.mp htstar_mem with heq | himg
    · -- tstar = t_zero: u' i₂ = 0, so positive support strictly shrinks!
      have hu'2 : u' i₂ = 0 := by
        dsimp only [u']
        rw [if_neg hi_ne.symm, if_pos rfl, heq]
        dsimp only [t_zero]
        field_simp
        ring
      have hu'_nz : ∀ i, 0 < u' i → K i ≠ ⊥ := by
        intro i hi
        dsimp only [u'] at hi
        split_ifs at hi with h1 h2
        · subst h1; exact hunz i₁ hi1_pos
        · subst h2; exact hunz i₂ hi2_pos
        · exact hunz i hi
      have hsub_pos : (Finset.univ.filter fun i => 0 < u' i) ⊂ (Finset.univ.filter fun i => 0 < u i) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun i hi => ?_, fun hEq => ?_⟩
        · have hui' := (Finset.mem_filter.mp hi).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
          dsimp only [u'] at hui'
          split_ifs at hui' with h1 h2
          · subst h1; exact hi1_pos
          · subst h2; exact hi2_pos
          · exact hui'
        · have hi2_in : i₂ ∈ Finset.univ.filter fun i => 0 < u i :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i₂, hi2_pos⟩
          rw [← hEq] at hi2_in
          have := (Finset.mem_filter.mp hi2_in).2
          linarith
      have hlt_card : (Finset.univ.filter fun i => 0 < u' i).card < m := by
        rw [← hcard]; exact Finset.card_lt_card hsub_pos
      obtain ⟨w', hBL', hobj', hdisj⟩ := ih _ hlt_card u' hu'_BL hu'_nz rfl
      exact ⟨w', hBL', le_trans hu'_obj hobj', hdisj⟩
    · -- tstar = ratio τ for some proper nonzero U*: U* is tight for u'!
      rcases Finset.mem_image.mp himg with ⟨τ, hτ, heq⟩
      rcases Finset.mem_filter.mp hτ with ⟨_, ⟨W, hWbot, hWtop, hWeq⟩, hslope⟩
      refine ⟨u', hu'_BL, hu'_obj, Or.inr ⟨W, hWbot, hWtop, ?_⟩⟩
      rw [hu'_sum_change (fun i => (finrank F ↥(K i ⊓ W) : ℝ)), ← heq]
      dsimp only [ratio]
      rw [← hWeq]
      dsimp only [tup]
      have hslopeW : d₂ * (finrank F ↥(K i₁ ⊓ W) : ℝ) - d₁ * (finrank F ↥(K i₂ ⊓ W) : ℝ) ≠ 0 :=
        ne_of_gt (by rw [← hWeq] at hslope; exact hslope)
      field_simp
      ring

/-! ### 6. BL Feasibility Restriction and Quotient Lemmas -/

/-- Restricting a BL-feasible system `(K_i, w_i)` on `V` to a subspace `W ≤ V` yields a
BL-feasible system `(K_i ∩ W, w_i)` on `W`. -/
lemma blFeasible_restrict {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {ι : Type*} [Fintype ι]
    {K : ι → Submodule F V} {w : ι → ℝ} (hBL : BLFeasible K w) (W : Submodule F V) :
    BLFeasible (F := F) (V := W) (fun i => Submodule.comap W.subtype (K i)) w := by
  refine ⟨hBL.1, fun U => ?_⟩
  let U_V : Submodule F V := U.map W.subtype
  have hU_dim : finrank F U_V = finrank F U :=
    LinearEquiv.finrank_eq (Submodule.equivMapOfInjective W.subtype Subtype.val_injective U).symm
  have hterm : ∀ i : ι, finrank F ↥(Submodule.comap W.subtype (K i) ⊓ U) = finrank F ↥(K i ⊓ U_V) := by
    intro i
    let e : ↥(Submodule.comap W.subtype (K i) ⊓ U) ≃ₗ[F] ↥(K i ⊓ U_V) :=
      { toFun := fun x => ⟨x.val.val, ⟨x.property.1, Submodule.mem_map_of_mem x.property.2⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y =>
          have hyW : y.val ∈ W := by
            rcases Submodule.mem_map.mp y.property.2 with ⟨u, _, hu⟩
            rw [← hu]; exact u.property
          ⟨⟨y.val, hyW⟩,
          ⟨y.property.1, by
            rcases Submodule.mem_map.mp y.property.2 with ⟨u, huU, hu⟩
            have : (⟨y.val, hyW⟩ : W) = u := Subtype.ext hu.symm
            rw [this]; exact huU⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact LinearEquiv.finrank_eq e
  simp_rw [hterm, ← hU_dim]
  exact hBL.2 U_V

/-- Pushing a BL-feasible system `(K_i, w_i)` on `V` to the quotient `V ⧸ W` by a tight subspace `W`
yields a BL-feasible system `(K_i.map W.mkQ, w_i)` on `V ⧸ W`. -/
lemma blFeasible_quotient {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {ι : Type*} [Fintype ι]
    {K : ι → Submodule F V} {w : ι → ℝ} (hBL : BLFeasible K w) (W : Submodule F V)
    (htight : ∑ i : ι, w i * (finrank F ↥(K i ⊓ W) : ℝ) = (finrank F W : ℝ)) :
    BLFeasible (F := F) (V := V ⧸ W) (fun i => (K i).map W.mkQ) w := by
  refine ⟨hBL.1, fun Q => ?_⟩
  let U : Submodule F V := Q.comap W.mkQ
  have hW_le_U : W ≤ U := fun v hv => by
    change W.mkQ v ∈ Q
    simp only [Submodule.mkQ_apply]
    rw [(Submodule.Quotient.mk_eq_zero W).mpr hv]
    exact Q.zero_mem
  -- finrank U = finrank W + finrank Q
  have hU_dim : finrank F U = finrank F W + finrank F Q := by
    let φ : U →ₗ[F] Q :=
      { toFun := fun u => ⟨W.mkQ u.val, u.property⟩
        map_add' := fun x y => by ext; simp
        map_smul' := fun c x => by ext; simp }
    have hsurj : Function.Surjective φ := by
      rintro ⟨q, hq⟩
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective W q
      exact ⟨⟨v, hq⟩, rfl⟩
    have hker : LinearMap.ker φ = Submodule.comap U.subtype W := by
      ext ⟨u, hu⟩
      simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, Subtype.ext_iff,
        ZeroMemClass.coe_zero, φ, LinearMap.coe_mk, AddHom.coe_mk]
      exact Submodule.Quotient.mk_eq_zero W
    have hrn := φ.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker,
      LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hW_le_U), add_comm] at hrn
    exact hrn.symm
  -- For each i, finrank ((K i).map W.mkQ ⊓ Q) = finrank (K i ⊓ U) - finrank (K i ⊓ W)
  have hterm : ∀ i : ι,
      finrank F ↥((K i).map W.mkQ ⊓ Q) + finrank F ↥(K i ⊓ W) = finrank F ↥(K i ⊓ U) := by
    intro i
    let ψ : ↥(K i ⊓ U) →ₗ[F] ↥((K i).map W.mkQ ⊓ Q) :=
      { toFun := fun x => ⟨W.mkQ x.val, ⟨Submodule.mem_map_of_mem x.property.1, x.property.2⟩⟩
        map_add' := fun x y => by ext; simp
        map_smul' := fun c x => by ext; simp }
    have hsurj : Function.Surjective ψ := by
      rintro ⟨q, hq1, hq2⟩
      rcases Submodule.mem_map.mp hq1 with ⟨v, hvK, rfl⟩
      exact ⟨⟨v, ⟨hvK, hq2⟩⟩, rfl⟩
    have hker : LinearMap.ker ψ = Submodule.comap (K i ⊓ U).subtype (K i ⊓ W) := by
      ext ⟨v, hvK, hvU⟩
      simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, Subtype.ext_iff,
        ZeroMemClass.coe_zero, Submodule.mem_inf, ψ, LinearMap.coe_mk, AddHom.coe_mk]
      exact ⟨fun h => ⟨hvK, (Submodule.Quotient.mk_eq_zero W).mp h⟩,
        fun h => (Submodule.Quotient.mk_eq_zero W).mpr h.2⟩
    have hrn := ψ.finrank_range_add_finrank_ker
    have hsub : K i ⊓ W ≤ K i ⊓ U := inf_le_inf_left (K i) hW_le_U
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker,
      LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hsub)] at hrn
    exact hrn
  have hsum_add :
      (∑ i : ι, w i * (finrank F ↥((K i).map W.mkQ ⊓ Q) : ℝ)) +
      (∑ i : ι, w i * (finrank F ↥(K i ⊓ W) : ℝ)) =
      ∑ i : ι, w i * (finrank F ↥(K i ⊓ U) : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_add, ← Nat.cast_add, hterm i]
  have hU_r : (finrank F U : ℝ) = (finrank F W : ℝ) + (finrank F Q : ℝ) := by exact_mod_cast hU_dim
  linarith [hBL.2 U]

/-- **Theorem 2 (`thm:delta-bl`), Part 1 (`C_BL(ℓ, m) ≤ F(ℓ, m)`)**:
For every field `F`, finite-dimensional `F`-vector space `V`, `m`-point set `S ⊆ V`, `ℓ ≥ 1`, and
BL-feasible system `(K_i, w_i)` on `V`, `∑_i w_i Δ_ℓ(S mod K_i) ≤ F(ℓ, m)`. -/
theorem theorem_delta_bl_bound.{u, v} {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (S : Finset V)
    {N : ℕ} (K : Fin N → Submodule F V) (w : Fin N → ℝ) (hBL : BLFeasible K w) :
    ∑ i : Fin N, w i * (deltaEll ℓ S (K i) : ℝ) ≤ (F_rec ℓ S.card : ℝ) := by
  classical
  -- Induct on d = finrank F V (uniformly over all V : Type v, ℓ ≥ 1, S, K, w)
  suffices h : ∀ d : ℕ, ∀ (V : Type v) [AddCommGroup V] [Module F V] [FiniteDimensional F V],
      finrank F V = d →
      ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ (S : Finset V) (N : ℕ) (K : Fin N → Submodule F V) (w : Fin N → ℝ),
        BLFeasible K w →
        ∑ i : Fin N, w i * (deltaEll ℓ S (K i) : ℝ) ≤ (F_rec ℓ S.card : ℝ) by
    exact h (finrank F V) V rfl ℓ hℓ S N K w hBL
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro V _ _ _ hdim ℓ hℓ S N K w hBL
    by_cases hS1 : S.card ≤ 1
    · -- S has ≤ 1 point, so Δ_ℓ = 0
      have h0 : ∀ i : Fin N, deltaEll ℓ S (K i) = 0 := fun i => by
        have := deltaEll_le_card_sub_one ℓ S (K i); omega
      simp [h0]
    -- Apply bl_max_tight_or_single
    have hc_bot : ∀ i : Fin N, K i = ⊥ → (deltaEll ℓ S (K i) : ℝ) = 0 := fun i hi => by
      rw [hi]
      have h0 : deltaEll ℓ S (⊥ : Submodule F V) = 0 := by
        have h1 := deltaEll_le_deltaInf ℓ S (⊥ : Submodule F V)
        unfold deltaInf at h1
        have hinj : Function.Injective (⊥ : Submodule F V).mkQ :=
          (LinearMap.ker_eq_bot.mp (Submodule.ker_mkQ ⊥))
        rw [Finset.card_image_of_injective _ hinj] at h1
        omega
      simp [h0]
    obtain ⟨w', hBL', hobj, hdisj⟩ :=
      bl_max_tight_or_single K w hBL (fun i => (deltaEll ℓ S (K i) : ℝ))
        (fun i => Nat.cast_nonneg _) hc_bot
    refine le_trans hobj ?_
    rcases hdisj with ⟨hle1, hcard1⟩ | ⟨W, hWbot, hWtop, hWtight⟩
    · -- Single-weight case: at most one i₀ has w' i₀ > 0, and w' i₀ ≤ 1
      have hsum_le : ∑ i : Fin N, w' i * (deltaEll ℓ S (K i) : ℝ) ≤ ((S.card - 1 : ℕ) : ℝ) := by
        by_cases hemp : (Finset.univ.filter fun i : Fin N => 0 < w' i) = ∅
        · have hzero : ∀ i : Fin N, w' i = 0 := fun i => by
            have hnot : ¬ 0 < w' i := fun h => by
              have : i ∈ (Finset.univ.filter fun i : Fin N => 0 < w' i) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
              rw [hemp] at this; exact Finset.notMem_empty i this
            linarith [hBL'.1 i]
          simp [hzero]
        · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
          have hsingle : ∀ i : Fin N, i ≠ i₀ → w' i * (deltaEll ℓ S (K i) : ℝ) = 0 := by
            intro i hne
            have hnot : ¬ 0 < w' i := by
              intro hpos
              have hi_in : i ∈ Finset.univ.filter fun j : Fin N => 0 < w' j :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩
              have h2 := Finset.one_lt_card.mpr ⟨i, hi_in, i₀, hi₀, hne⟩
              omega
            have h0 : w' i = 0 := by linarith [hBL'.1 i]
            simp [h0]
          rw [Finset.sum_eq_single i₀ (fun i _ hne => hsingle i hne) (fun h => absurd (Finset.mem_univ i₀) h)]
          calc
            w' i₀ * (deltaEll ℓ S (K i₀) : ℝ) ≤ 1 * (deltaEll ℓ S (K i₀) : ℝ) :=
              mul_le_mul_of_nonneg_right (hle1 i₀) (Nat.cast_nonneg _)
            _ = (deltaEll ℓ S (K i₀) : ℝ) := one_mul _
            _ ≤ ((S.card - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (deltaEll_le_card_sub_one ℓ S (K i₀))
      exact le_trans hsum_le (Nat.cast_le.mpr (F_rec_ge_sub_one ℓ S.card hℓ))
    · -- Tight proper subspace W: finrank W < d and finrank (V ⧸ W) < d
      have hW_lt : finrank F W < d := by
        rw [← hdim]
        exact Submodule.finrank_lt hWtop
      have hQ_lt : finrank F (V ⧸ W) < d := by
        have hadd := Submodule.finrank_quotient_add_finrank W
        have hW_pos : 0 < finrank F W :=
          Nat.pos_of_ne_zero (fun h => hWbot (Submodule.finrank_eq_zero.mp h))
        omega
      let X : Finset (V ⧸ W) := S.image W.mkQ
      let Sx : (V ⧸ W) → Finset V := fun x => S.filter (fun p => W.mkQ p = x)
      let maxR : ℕ := X.sup (fun x => (Sx x).card)
      -- Apply coupled splitting to each K i
      have hsplit_sum :
          ∑ i : Fin N, w' i * (deltaEll ℓ S (K i) : ℝ) ≤
            (∑ x ∈ X, ∑ i : Fin N, w' i * (deltaEll ℓ (Sx x) (K i ⊓ W) : ℝ)) +
            ∑ t ∈ Finset.Icc 1 (min ℓ maxR),
              ∑ i : Fin N, w' i * (deltaEll (ℓ / t) (X.filter fun x => t ≤ (Sx x).card) ((K i).map W.mkQ) : ℝ) := by
        calc
          ∑ i : Fin N, w' i * (deltaEll ℓ S (K i) : ℝ)
              ≤ ∑ i : Fin N, w' i *
                  ((∑ x ∈ X, (deltaEll ℓ (Sx x) (K i ⊓ W) : ℝ)) +
                   ∑ t ∈ Finset.Icc 1 (min ℓ maxR),
                     (deltaEll (ℓ / t) (X.filter fun x => t ≤ (Sx x).card) ((K i).map W.mkQ) : ℝ)) := by
                refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hBL'.1 i)
                have h1 := (deltaEll_splitting ℓ S W (K i)).1
                exact_mod_cast h1
          _ = _ := by
                simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
                congr 1 <;> rw [Finset.sum_comm]
      -- Bound each x-term by IH on W (translating Sx x into W)
      have hW_BL := blFeasible_restrict hBL' W
      have hQ_BL := blFeasible_quotient hBL' W hWtight
      have hx_bound : ∀ x ∈ X,
          ∑ i : Fin N, w' i * (deltaEll ℓ (Sx x) (K i ⊓ W) : ℝ) ≤ (F_rec ℓ (Sx x).card : ℝ) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨p₀, hp₀S, rfl⟩
        -- Map Sx (W.mkQ p₀) into W via p ↦ ⟨p - p₀, ...⟩
        let SxW : Finset W := (Sx (W.mkQ p₀)).attach.image fun p =>
          ⟨p.val - p₀, (Submodule.Quotient.eq W).mp (by simpa [Submodule.mkQ_apply] using (Finset.mem_filter.mp p.property).2)⟩
        have hSxW_card : SxW.card = (Sx (W.mkQ p₀)).card := by
          rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (sub_left_injective (Subtype.mk.inj h))),
            Finset.card_attach]
        have hdelta_eq : ∀ i : Fin N,
            deltaEll ℓ (Sx (W.mkQ p₀)) (K i ⊓ W) =
            deltaEll ℓ SxW (Submodule.comap W.subtype (K i)) := by
          intro i
          -- Translate Sx by -p₀, then map into W via W.subtype; both preserve Δ_ℓ
          let KiW := Submodule.comap W.subtype (K i)
          -- Isomorphism of occupied cosets via p ↦ ⟨p - p₀, _⟩
          have hfib : ∀ p (hp : p ∈ Sx (W.mkQ p₀)),
              fiberCard (Sx (W.mkQ p₀)) (K i ⊓ W) ((K i ⊓ W).mkQ p) =
              fiberCard SxW KiW (KiW.mkQ ⟨p - p₀, (Submodule.Quotient.eq W).mp (Finset.mem_filter.mp hp).2⟩) := by
            intro p hp
            unfold fiberCard
            refine Finset.card_bij (fun q hq =>
              ⟨q - p₀, (Submodule.Quotient.eq W).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2⟩) ?_ ?_ ?_
            · intro q hq
              rcases Finset.mem_filter.mp hq with ⟨hqSx, hqeq⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨⟨q, hqSx⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
              apply (Submodule.Quotient.eq KiW).mpr
              change (q - p₀) - (p - p₀) ∈ K i
              rw [show (q - p₀) - (p - p₀) = q - p by abel]
              exact ((Submodule.Quotient.eq (K i ⊓ W)).mp hqeq).1
            · intro q₁ _ q₂ _ h; exact sub_left_injective (Subtype.mk.inj h)
            · intro w hw
              rcases Finset.mem_filter.mp hw with ⟨hwSxW, hweq⟩
              rcases Finset.mem_image.mp hwSxW with ⟨⟨q, hqSx⟩, _, rfl⟩
              refine ⟨q, Finset.mem_filter.mpr ⟨hqSx, (Submodule.Quotient.eq (K i ⊓ W)).mpr ⟨?_, ?_⟩⟩, rfl⟩
              · have hK : (q - p₀) - (p - p₀) ∈ K i := (Submodule.Quotient.eq KiW).mp hweq
                simpa [sub_sub_sub_cancel_right] using hK
              · exact (Submodule.Quotient.eq W).mp
                  ((Finset.mem_filter.mp hqSx).2.trans (Finset.mem_filter.mp hp).2.symm)
          -- Hence both deltaElls are equal by deltaEll_le_iff in both directions
          apply le_antisymm
          · rw [deltaEll_le_iff]
            intro T hT_sub hT_card
            have hex : ∀ q ∈ T, ∃ p ∈ Sx (W.mkQ p₀), (K i ⊓ W).mkQ p = q := fun q hq =>
              Finset.mem_image.mp (hT_sub hq)
            let ψ : T → V ⧸ (K i ⊓ W) → W ⧸ KiW := fun q _ =>
              KiW.mkQ ⟨Classical.choose (hex q.val q.property) - p₀,
                (Submodule.Quotient.eq W).mp (Finset.mem_filter.mp (Classical.choose_spec (hex q.val q.property)).1).2⟩
            let T' : Finset (W ⧸ KiW) := T.attach.image fun q => ψ q q.val
            have hψ_inj : Function.Injective (fun q : T => ψ q q.val) := by
              intro q₁ q₂ heq
              apply Subtype.ext
              have h1 := Classical.choose_spec (hex q₁.val q₁.property)
              have h2 := Classical.choose_spec (hex q₂.val q₂.property)
              rw [← h1.2, ← h2.2]
              apply (Submodule.Quotient.eq (K i ⊓ W)).mpr
              refine ⟨?_, (Submodule.Quotient.eq W).mp ((Finset.mem_filter.mp h1.1).2.trans (Finset.mem_filter.mp h2.1).2.symm)⟩
              have hK : (Classical.choose (hex q₁.val q₁.property) - p₀) -
                  (Classical.choose (hex q₂.val q₂.property) - p₀) ∈ K i := (Submodule.Quotient.eq KiW).mp heq
              simpa [sub_sub_sub_cancel_right] using hK
            have hT'_sub : T' ⊆ SxW.image KiW.mkQ := by
              intro u hu
              rcases Finset.mem_image.mp hu with ⟨q, _, rfl⟩
              exact Finset.mem_image_of_mem KiW.mkQ
                (Finset.mem_image.mpr ⟨⟨Classical.choose (hex q.val q.property),
                  (Classical.choose_spec (hex q.val q.property)).1⟩, Finset.mem_attach _ _, rfl⟩)
            have hT'_card : T'.card ≤ ℓ := le_trans Finset.card_image_le (by simpa using hT_card)
            have hsum_eq : ∑ q ∈ T, (fiberCard (Sx (W.mkQ p₀)) (K i ⊓ W) q - 1) =
                ∑ u ∈ T', (fiberCard SxW KiW u - 1) := by
              rw [← Finset.sum_attach T, Finset.sum_image (fun a _ b _ h => hψ_inj h)]
              refine Finset.sum_congr rfl fun q _ => ?_
              have hq := Classical.choose_spec (hex q.val q.property)
              rw [← hq.2, hfib _ hq.1]
            rw [hsum_eq]
            exact le_deltaEll_of_subset T' hT'_sub hT'_card
          · rw [deltaEll_le_iff]
            intro T' hT'_sub hT'_card
            have hex : ∀ u ∈ T', ∃ (p : V) (hp : p ∈ Sx (W.mkQ p₀)),
                KiW.mkQ ⟨p - p₀, (Submodule.Quotient.eq W).mp (Finset.mem_filter.mp hp).2⟩ = u := by
              intro u hu
              rcases Finset.mem_image.mp (hT'_sub hu) with ⟨w, hw, rfl⟩
              rcases Finset.mem_image.mp hw with ⟨⟨p, hp⟩, _, rfl⟩
              exact ⟨p, hp, rfl⟩
            let T : Finset (V ⧸ (K i ⊓ W)) := T'.attach.image fun u =>
              (K i ⊓ W).mkQ (Classical.choose (hex u.val u.property))
            have hφ_inj : Function.Injective (fun u : T' =>
                (K i ⊓ W).mkQ (Classical.choose (hex u.val u.property))) := by
              intro u₁ u₂ heq
              apply Subtype.ext
              have h1 := Classical.choose_spec (hex u₁.val u₁.property)
              have h2 := Classical.choose_spec (hex u₂.val u₂.property)
              rw [← h1.2, ← h2.2]
              apply (Submodule.Quotient.eq KiW).mpr
              change (Classical.choose (hex u₁.val u₁.property) - p₀) -
                (Classical.choose (hex u₂.val u₂.property) - p₀) ∈ K i
              rw [show (Classical.choose (hex u₁.val u₁.property) - p₀) -
                (Classical.choose (hex u₂.val u₂.property) - p₀) =
                Classical.choose (hex u₁.val u₁.property) - Classical.choose (hex u₂.val u₂.property) by abel]
              exact ((Submodule.Quotient.eq (K i ⊓ W)).mp heq).1
            have hT_sub : T ⊆ (Sx (W.mkQ p₀)).image (K i ⊓ W).mkQ := by
              intro q hq
              rcases Finset.mem_image.mp hq with ⟨u, _, rfl⟩
              exact Finset.mem_image_of_mem _ (Classical.choose_spec (hex u.val u.property)).1
            have hT_card : T.card ≤ ℓ := le_trans Finset.card_image_le (by simpa using hT'_card)
            have hsum_eq : ∑ u ∈ T', (fiberCard SxW KiW u - 1) =
                ∑ q ∈ T, (fiberCard (Sx (W.mkQ p₀)) (K i ⊓ W) q - 1) := by
              rw [← Finset.sum_attach T', Finset.sum_image (fun a _ b _ h => hφ_inj h)]
              refine Finset.sum_congr rfl fun u _ => ?_
              have hu := Classical.choose_spec (hex u.val u.property)
              calc fiberCard SxW KiW u.val - 1
                  = fiberCard SxW KiW (KiW.mkQ ⟨Classical.choose (hex u.val u.property) - p₀,
                      (Submodule.Quotient.eq W).mp (Finset.mem_filter.mp hu.1).2⟩) - 1 := by rw [hu.2]
                _ = fiberCard (Sx (W.mkQ p₀)) (K i ⊓ W) ((K i ⊓ W).mkQ (Classical.choose (hex u.val u.property))) - 1 := by
                      rw [← hfib _ hu.1]
            rw [hsum_eq]
            exact le_deltaEll_of_subset T hT_sub hT_card
        simp_rw [hdelta_eq]
        rw [← hSxW_card]
        exact ih (finrank F W) hW_lt W rfl ℓ hℓ SxW N (fun i => Submodule.comap W.subtype (K i)) w' hW_BL
      -- Bound each t-term by IH on V ⧸ W
      have ht_bound : ∀ t ∈ Finset.Icc 1 (min ℓ maxR),
          ∑ i : Fin N, w' i * (deltaEll (ℓ / t) (X.filter fun x => t ≤ (Sx x).card) ((K i).map W.mkQ) : ℝ) ≤
            (F_rec (ℓ / t) (X.filter fun x => t ≤ (Sx x).card).card : ℝ) := by
        intro t ht
        have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
        have htℓ : t ≤ ℓ := le_trans (Finset.mem_Icc.mp ht).2 (min_le_left _ _)
        have hdiv_pos : 1 ≤ ℓ / t := Nat.div_pos htℓ (by omega)
        exact ih (finrank F (V ⧸ W)) hQ_lt (V ⧸ W) rfl (ℓ / t) hdiv_pos
          (X.filter fun x => t ≤ (Sx x).card) N (fun i => (K i).map W.mkQ) w' hQ_BL
      -- Combine using F_rec_ge_partition (or degenerate p = 1 / maxR = 1 / ℓ = 1 cases)
      have hcomb :
          (∑ x ∈ X, (F_rec ℓ (Sx x).card : ℝ)) +
          (∑ t ∈ Finset.Icc 1 (min ℓ maxR), (F_rec (ℓ / t) (X.filter fun x => t ≤ (Sx x).card).card : ℝ)) ≤
          (F_rec ℓ S.card : ℝ) := by
        norm_cast
        have hsum_Sx : ∑ x ∈ X, (Sx x).card = S.card := by
          exact (Finset.card_eq_sum_card_image W.mkQ S).symm
        have hSx_pos : ∀ x ∈ X, 1 ≤ (Sx x).card := fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
          exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
        by_cases hℓ1 : ℓ = 1
        · subst hℓ1
          have hX_pos : 1 ≤ X.card := by
            have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
            exact Finset.card_pos.mpr (hSne.image W.mkQ)
          have hmaxR_pos : 1 ≤ maxR := by
            obtain ⟨x, hx⟩ := Finset.card_pos.mp hX_pos
            exact le_trans (hSx_pos x hx) (Finset.le_sup (f := fun y => (Sx y).card) hx)
          have hmin1 : min 1 maxR = 1 := by omega
          rw [hmin1, Finset.Icc_self, Finset.sum_singleton, Nat.div_one]
          simp only [F_rec_one]
          have hfilt1 : X.filter (fun x => 1 ≤ (Sx x).card) = X :=
            Finset.filter_true_of_mem hSx_pos
          rw [hfilt1]
          have hsum_sub : ∑ x ∈ X, ((Sx x).card - 1) + X.card = S.card := by
            have h1 : ∑ x ∈ X, ((Sx x).card - 1) + ∑ _x ∈ X, 1 = ∑ x ∈ X, (Sx x).card := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun x hx => Nat.sub_add_cancel (hSx_pos x hx)
            simpa [hsum_Sx] using h1
          omega
        have hℓ2 : 2 ≤ ℓ := by omega
        by_cases hX1 : X.card ≤ 1
        · -- p = 1: single coset x₀ with (Sx x₀).card = S.card
          have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
          have hX_eq1 : X.card = 1 := le_antisymm hX1 (Finset.card_pos.mpr (hSne.image W.mkQ))
          obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp hX_eq1
          have hSx0 : (Sx x₀).card = S.card := by rw [hx₀, Finset.sum_singleton] at hsum_Sx; exact hsum_Sx
          have h2nd : ∑ t ∈ Finset.Icc 1 (min ℓ maxR),
              F_rec (ℓ / t) (X.filter fun x => t ≤ (Sx x).card).card = 0 := by
            apply Finset.sum_eq_zero
            intro t _
            have hle1 : (X.filter fun x => t ≤ (Sx x).card).card ≤ 1 := by
              calc _ ≤ X.card := Finset.card_le_card (Finset.filter_subset _ _)
                _ = 1 := hX_eq1
            match h : (X.filter fun x => t ≤ (Sx x).card).card with
            | 0 => exact F_rec_zero_right _
            | 1 => exact F_rec_one_right _
            | _ + 2 => omega
          rw [h2nd, add_zero, hx₀, Finset.sum_singleton, hSx0]
        by_cases hmax1 : maxR ≤ 1
        · -- maxR = 1: all (Sx x).card = 1, so X.card = S.card
          have hSx1 : ∀ x ∈ X, (Sx x).card = 1 := fun x hx =>
            le_antisymm (le_trans (Finset.le_sup (f := fun y => (Sx y).card) hx) hmax1) (hSx_pos x hx)
          have hX_eq_S : X.card = S.card := by
            have := hsum_Sx
            rw [Finset.sum_congr rfl (fun x hx => hSx1 x hx)] at this
            simpa using this
          have h1st : ∑ x ∈ X, F_rec ℓ (Sx x).card = 0 :=
            Finset.sum_eq_zero fun x hx => by rw [hSx1 x hx, F_rec_one_right]
          have hmaxR_eq1 : maxR = 1 := by
            have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
            obtain ⟨x, hx⟩ := hSne.image W.mkQ
            exact le_antisymm hmax1 (le_trans (hSx_pos x hx) (Finset.le_sup (f := fun y => (Sx y).card) hx))
          rw [h1st, zero_add, hmaxR_eq1, min_eq_right (by omega : 1 ≤ ℓ), Finset.Icc_self,
            Finset.sum_singleton, Nat.div_one, Finset.filter_true_of_mem hSx_pos, hX_eq_S]
        -- Nontrivial partition: X.card ≥ 2 and maxR ≥ 2!
        let r : List ℕ := (X.toList.map fun x => (Sx x).card).mergeSort (fun a b => decide (a ≥ b))
        have hr_perm : r.Perm (X.toList.map fun x => (Sx x).card) := List.mergeSort_perm _ _
        have hr_sum : r.sum = S.card := by
          rw [hr_perm.sum_eq, sum_map_toList, hsum_Sx]
        have hr_pos : ∀ a ∈ r, 1 ≤ a := by
          intro a ha
          rcases List.mem_map.mp (hr_perm.subset ha) with ⟨x, hx, rfl⟩
          exact hSx_pos x (Finset.mem_toList.mp hx)
        have hr_sort : r.Pairwise (· ≥ ·) := by
          have hpw := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≥ b))
            (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
            (by intro a b; by_cases h : a ≥ b <;> simp [h]; omega) (X.toList.map fun x => (Sx x).card)
          exact hpw.imp fun h => decide_eq_true_eq.mp h
        have hr_len : 2 ≤ r.length := by
          rw [hr_perm.length_eq, List.length_map, Finset.length_toList]; omega
        have hr_head : r.headD 0 = maxR := by
          cases hr_eq : r with
          | nil => rw [hr_eq] at hr_len; simp at hr_len
          | cons r₁ rest =>
            simp only [List.headD_cons]
            apply le_antisymm
            · have hmem1 : r₁ ∈ X.toList.map (fun x => (Sx x).card) :=
                hr_perm.subset (by rw [hr_eq]; exact List.mem_cons_self)
              rcases List.mem_map.mp hmem1 with ⟨x, hx, rfl⟩
              exact Finset.le_sup (f := fun y => (Sx y).card) (Finset.mem_toList.mp hx)
            · apply Finset.sup_le
              intro x hx
              have hmemx : (Sx x).card ∈ r :=
                hr_perm.symm.subset (List.mem_map_of_mem (Finset.mem_toList.mpr hx))
              rw [hr_eq] at hmemx hr_sort
              rcases List.mem_cons.mp hmemx with hEq | hrest
              · exact le_of_eq hEq
              · exact (List.pairwise_cons.mp hr_sort).1 _ hrest
        have hr1 : ∀ r₁ t, r = r₁ :: t → 2 ≤ r₁ := fun r₁ t heq => by
          have : r.headD 0 = r₁ := by rw [heq]; rfl
          rw [← this, hr_head]; omega
        have hpart := F_rec_ge_partition ℓ S.card hℓ2 r hr_sum hr_pos hr_sort hr_len hr1
        have h1_eq : (r.map (F_rec ℓ)).sum = ∑ x ∈ X, F_rec ℓ (Sx x).card := by
          rw [(hr_perm.map (F_rec ℓ)).sum_eq, List.map_map, sum_map_toList]
          rfl
        have hconj_eq : ∀ t, conjPart r t = (X.filter fun x => t ≤ (Sx x).card).card := by
          intro t
          unfold conjPart
          rw [hr_perm.countP_eq, List.countP_map, List.countP_eq_length_filter]
          have hperm_f : (X.filter fun x => t ≤ (Sx x).card).toList.Perm
              (X.toList.filter fun x => decide (t ≤ (Sx x).card)) := by
            rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) ((Finset.nodup_toList _).filter _)]
            intro x; simp
          change (X.toList.filter fun x => decide (t ≤ (Sx x).card)).length = _
          rw [← hperm_f.length_eq, Finset.length_toList]
        rw [h1_eq, hr_head] at hpart
        simp_rw [hconj_eq] at hpart
        exact hpart
      calc
        ∑ i : Fin N, w' i * (deltaEll ℓ S (K i) : ℝ)
            ≤ (∑ x ∈ X, ∑ i : Fin N, w' i * (deltaEll ℓ (Sx x) (K i ⊓ W) : ℝ)) +
              ∑ t ∈ Finset.Icc 1 (min ℓ maxR),
                ∑ i : Fin N, w' i * (deltaEll (ℓ / t) (X.filter fun x => t ≤ (Sx x).card) ((K i).map W.mkQ) : ℝ) :=
              hsplit_sum
        _ ≤ (∑ x ∈ X, (F_rec ℓ (Sx x).card : ℝ)) +
            (∑ t ∈ Finset.Icc 1 (min ℓ maxR), (F_rec (ℓ / t) (X.filter fun x => t ≤ (Sx x).card).card : ℝ)) :=
              add_le_add (Finset.sum_le_sum hx_bound) (Finset.sum_le_sum ht_bound)
        _ ≤ (F_rec ℓ S.card : ℝ) := hcomb

/-! ### 7. Step 3: Young-Diagram Hyperbola Lemma and Linear Bound `F(ℓ, m) ≤ A_ℓ * m - β_{ℓ, m}` -/

/-- `A_k = ⌊log₂ k⌋ + 1` for `k ≥ 1` (equals `Nat.log 2 k + 1`). -/
def A_log (k : ℕ) : ℕ := Nat.log 2 k + 1

/-- `β_{ℓ, m} = A_ℓ + ∑_{t=2}^{min(m, ℓ)} A_{⌊ℓ / t⌋}`. -/
def beta_log (ℓ m : ℕ) : ℕ :=
  A_log ℓ + ∑ t ∈ Finset.Icc 2 (min m ℓ), A_log (ℓ / t)

/-- Elementary Young-diagram hyperbola fact: for any nonincreasing column heights
`c : ℕ → ℕ` with `∑_{t=1}^{r₁} c t = m` and any `K ∈ [1, m]`,
`K ≤ ∑_{t=1}^{r₁} min (c t) (K / t)`. -/
lemma young_hyperbola_count (r₁ m K : ℕ) (c : ℕ → ℕ)
    (hc_anti : ∀ t₁ t₂, 1 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ r₁ → c t₂ ≤ c t₁)
    (hc_sum : ∑ t ∈ Finset.Icc 1 r₁, c t = m) (hK_le : K ≤ m) :
    K ≤ ∑ t ∈ Finset.Icc 1 r₁, min (c t) (K / t) := by
  by_cases hall : ∀ t ∈ Finset.Icc 1 r₁, c t ≤ K / t
  · have heq : ∑ t ∈ Finset.Icc 1 r₁, min (c t) (K / t) = m := by
      rw [← hc_sum]
      exact Finset.sum_congr rfl fun t ht => min_eq_left (hall t ht)
    omega
  · push Not at hall
    rcases hall with ⟨t₀, ht₀, hct₀⟩
    have ht₀1 : 1 ≤ t₀ := (Finset.mem_Icc.mp ht₀).1
    have ht₀r : t₀ ≤ r₁ := (Finset.mem_Icc.mp ht₀).2
    let q := K / t₀
    let r' := K % t₀
    have hK_eq : t₀ * q + r' = K := Nat.div_add_mod K t₀
    have hr'_lt : r' < t₀ := Nat.mod_lt K (by omega)
    -- Every t ∈ [1, t₀] has c t ≥ c t₀ ≥ q + 1
    have hc_ge : ∀ t ∈ Finset.Icc 1 t₀, q + 1 ≤ c t := fun t ht =>
      le_trans hct₀ (hc_anti t t₀ (Finset.mem_Icc.mp ht).1 (Finset.mem_Icc.mp ht).2 ht₀r)
    -- For 1 ≤ t ≤ r', t * (q + 1) ≤ K, so q + 1 ≤ K / t
    have hdiv_ge1 : ∀ t ∈ Finset.Icc 1 r', q + 1 ≤ K / t := by
      intro t ht
      have ht1 := (Finset.mem_Icc.mp ht).1
      have htr := (Finset.mem_Icc.mp ht).2
      rw [Nat.le_div_iff_mul_le (by omega : 0 < t)]
      have h1 : (q + 1) * t ≤ (q + 1) * r' := Nat.mul_le_mul_left _ htr
      have h2 : (r' + 1) * q + r' ≤ t₀ * q + r' :=
        Nat.add_le_add_right (Nat.mul_le_mul_right q (by omega : r' + 1 ≤ t₀)) r'
      have h3 : (q + 1) * r' = r' * q + r' := by ring
      have h4 : r' * q + r' ≤ (r' + 1) * q + r' := by
        rw [Nat.add_one_mul]; linarith
      linarith
    -- For r' + 1 ≤ t ≤ t₀, q ≤ K / t
    have hdiv_ge2 : ∀ t ∈ Finset.Icc (r' + 1) t₀, q ≤ K / t := by
      intro t ht
      have ht1 := (Finset.mem_Icc.mp ht).1
      have htt0 := (Finset.mem_Icc.mp ht).2
      rw [Nat.le_div_iff_mul_le (by omega : 0 < t)]
      have h1 : q * t ≤ q * t₀ := Nat.mul_le_mul_left q htt0
      rw [Nat.mul_comm] at h1; linarith
    -- Split Icc 1 t₀ = Icc 1 r' ∪ Icc (r' + 1) t₀
    have hsub : Finset.Icc 1 t₀ ⊆ Finset.Icc 1 r₁ := Finset.Icc_subset_Icc_right ht₀r
    have hpart : Finset.Icc 1 t₀ = Finset.Icc 1 r' ∪ Finset.Icc (r' + 1) t₀ := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 r') (Finset.Icc (r' + 1) t₀) := by
      rw [Finset.disjoint_left]; intro t h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    calc
      K = r' * (q + 1) + (t₀ - r') * q := by
            have : r' * (q + 1) + (t₀ - r') * q = (r' + (t₀ - r')) * q + r' := by ring
            rw [this, Nat.add_sub_of_le (le_of_lt hr'_lt), hK_eq]
      _ = (∑ _t ∈ Finset.Icc 1 r', (q + 1)) + ∑ _t ∈ Finset.Icc (r' + 1) t₀, q := by
            simp [Nat.card_Icc]
      _ ≤ (∑ t ∈ Finset.Icc 1 r', min (c t) (K / t)) +
          ∑ t ∈ Finset.Icc (r' + 1) t₀, min (c t) (K / t) := by
            apply Nat.add_le_add
            · refine Finset.sum_le_sum fun t ht => le_min (hc_ge t (by
                simp only [Finset.mem_Icc] at ht ⊢; omega)) (hdiv_ge1 t ht)
            · refine Finset.sum_le_sum fun t ht => le_min (le_trans (Nat.le_succ q) (hc_ge t (by
                simp only [Finset.mem_Icc] at ht ⊢; omega))) (hdiv_ge2 t ht)
      _ = ∑ t ∈ Finset.Icc 1 t₀, min (c t) (K / t) := by
            rw [hpart, Finset.sum_union hdisj]
      _ ≤ ∑ t ∈ Finset.Icc 1 r₁, min (c t) (K / t) := Finset.sum_le_sum_of_subset hsub

lemma A_log_mono {a b : ℕ} (h : a ≤ b) : A_log a ≤ A_log b :=
  Nat.add_le_add_right (Nat.log_mono_right h) 1

lemma A_log_div_two (ℓ : ℕ) (hℓ : 2 ≤ ℓ) : A_log (ℓ / 2) + 1 = A_log ℓ := by
  unfold A_log
  have h := Nat.log_div_base 2 ℓ
  have hpos : 1 ≤ Nat.log 2 ℓ := by
    rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]; norm_num; omega
  omega

/-- **Theorem 2 (`thm:delta-bl`), Part 2 (Linear Upper Bound, eq. (10))**:
For all `ℓ ≥ 1` and `m ≥ 1`, `F(ℓ, m) + β_{ℓ, m} ≤ A_ℓ * m` (i.e., `F(ℓ, m) ≤ A_ℓ * m - β_{ℓ, m}`). -/
theorem theorem_delta_bl_linear (ℓ m : ℕ) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    F_rec ℓ m + beta_log ℓ m ≤ A_log ℓ * m := by
  -- Double strong induction on (ℓ, m)
  induction ℓ using Nat.strong_induction_on generalizing m with
  | _ ℓ ihℓ =>
    induction m using Nat.strong_induction_on with
    | _ m ihm =>
      by_cases hℓ1 : ℓ = 1
      · subst hℓ1
        have hA1 : A_log 1 = 1 := by simp [A_log]
        have hb1 : beta_log 1 m = 1 := by
          unfold beta_log
          have hemp : Finset.Icc 2 (min m 1) = ∅ := by ext x; simp
          rw [hemp, Finset.sum_empty, add_zero, hA1]
        rw [F_rec_one, hb1, hA1, one_mul]; omega
      have hℓ2 : 2 ≤ ℓ := by omega
      match m with
      | 0 => omega
      | 1 =>
        rw [F_rec_one_right, zero_add, mul_one]
        unfold beta_log
        have hemp : Finset.Icc 2 (min 1 ℓ) = ∅ := by ext x; simp
        rw [hemp, Finset.sum_empty, add_zero]
      | 2 =>
        rw [F_rec_two_right ℓ hℓ]
        unfold beta_log
        have hmin2 : min 2 ℓ = 2 := by omega
        rw [hmin2, Finset.Icc_self, Finset.sum_singleton]
        have hdiv2 := A_log_div_two ℓ hℓ2
        omega
      | k + 3 =>
        -- Unfold F_rec ℓ (k + 3) as max of (k + 2) and all nontrivial partitions
        obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = ℓ' + 2 := ⟨ℓ - 2, by omega⟩
        -- Bound the base term k + 2
        have hbase : (k + 2) + beta_log (ℓ' + 2) (k + 3) ≤ A_log (ℓ' + 2) * (k + 3) := by
          unfold beta_log
          have hterm : ∀ t ∈ Finset.Icc 2 (min (k + 3) (ℓ' + 2)),
              A_log ((ℓ' + 2) / t) ≤ A_log (ℓ' + 2) - 1 := by
            intro t ht
            have ht2 : 2 ≤ t := (Finset.mem_Icc.mp ht).1
            have hle : (ℓ' + 2) / t ≤ (ℓ' + 2) / 2 := Nat.div_le_div_left ht2 (by norm_num)
            have h1 := A_log_mono hle
            have h2 := A_log_div_two (ℓ' + 2) (by omega)
            omega
          have hsum_le : ∑ t ∈ Finset.Icc 2 (min (k + 3) (ℓ' + 2)), A_log ((ℓ' + 2) / t) ≤
              (min (k + 3) (ℓ' + 2) - 1) * (A_log (ℓ' + 2) - 1) := by
            calc
              _ ≤ ∑ _t ∈ Finset.Icc 2 (min (k + 3) (ℓ' + 2)), (A_log (ℓ' + 2) - 1) :=
                Finset.sum_le_sum hterm
              _ = (min (k + 3) (ℓ' + 2) - 1) * (A_log (ℓ' + 2) - 1) := by
                simp only [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
                have : min (k + 3) (ℓ' + 2) + 1 - 2 = min (k + 3) (ℓ' + 2) - 1 := by omega
                rw [this]
          have hA_ge2 : 2 ≤ A_log (ℓ' + 2) := by
            have := A_log_div_two (ℓ' + 2) (by omega)
            have : 1 ≤ A_log ((ℓ' + 2) / 2) := by unfold A_log; omega
            omega
          have hmin_le : min (k + 3) (ℓ' + 2) - 1 ≤ k + 2 := by omega
          have hmul : (min (k + 3) (ℓ' + 2) - 1) * (A_log (ℓ' + 2) - 1) ≤ (k + 2) * (A_log (ℓ' + 2) - 1) :=
            Nat.mul_le_mul_right _ hmin_le
          have hmul_eq : (k + 2) + A_log (ℓ' + 2) + (k + 2) * (A_log (ℓ' + 2) - 1) =
              A_log (ℓ' + 2) * (k + 3) := by
            have h1 : (k + 2) + (k + 2) * (A_log (ℓ' + 2) - 1) = (k + 2) * A_log (ℓ' + 2) := by
              have : 1 + (A_log (ℓ' + 2) - 1) = A_log (ℓ' + 2) := by omega
              calc (k + 2) + (k + 2) * (A_log (ℓ' + 2) - 1)
                  = (k + 2) * (1 + (A_log (ℓ' + 2) - 1)) := by ring
                _ = (k + 2) * A_log (ℓ' + 2) := by rw [this]
            linarith
          omega
        -- Bound every nontrivial partition r in partitionsDesc (k + 3) (k + 2)
        have hpart_bound : ∀ r ∈ partitionsDesc (k + 3) (k + 2),
            ∀ r₁ rest, r = r₁ :: rest → 2 ≤ r₁ → 2 ≤ r.length →
            (r.map (F_rec (ℓ' + 2))).sum +
              (∑ t ∈ Finset.Icc 1 (min (ℓ' + 2) r₁), F_rec ((ℓ' + 2) / t) (conjPart r t)) +
              beta_log (ℓ' + 2) (k + 3) ≤ A_log (ℓ' + 2) * (k + 3) := by
          intro r hr r₁ rest hr_eq hr1 hr_len
          obtain ⟨hsum, hbnd, hsort⟩ := partitionsDesc_spec r (k + 3) (k + 2) hr
          -- Apply IH to each x ∈ r (since x ≤ k + 2 < k + 3)
          have hih_r : (r.map (F_rec (ℓ' + 2))).sum + (r.map (beta_log (ℓ' + 2))).sum ≤
              A_log (ℓ' + 2) * (k + 3) := by
            have h1 : ∀ (L : List ℕ), (∀ x ∈ L, 1 ≤ x ∧ x ≤ k + 2) →
                (L.map (F_rec (ℓ' + 2))).sum + (L.map (beta_log (ℓ' + 2))).sum ≤
                A_log (ℓ' + 2) * L.sum := by
              intro L
              induction L with
              | nil => intro _; simp
              | cons a t iht =>
                intro hL
                have ha := hL a (by simp)
                have hih_a := ihm a (by omega) ha.1
                have hih_t := iht (fun x hx => hL x (List.mem_cons_of_mem _ hx))
                simp only [List.map_cons, List.sum_cons, Nat.mul_add]
                omega
            rw [← hsum]
            exact h1 r hbnd
          -- Double counting: (r.map (beta_log (ℓ' + 2))).sum = A_ℓ * c_1 + ∑_{t=2}^{min ℓ r₁} A_{ℓ/t} * c_t
          have hmax_part : ∀ x ∈ r, x ≤ r₁ := by
            rw [hr_eq] at hsort ⊢
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hxt
            · exact le_rfl
            · exact (List.pairwise_cons.mp hsort).1 x hxt
          have hbeta_dc : (r.map (beta_log (ℓ' + 2))).sum =
              A_log (ℓ' + 2) * conjPart r 1 +
              ∑ t ∈ Finset.Icc 2 (min (ℓ' + 2) r₁), A_log ((ℓ' + 2) / t) * conjPart r t := by
            have h1 : ∀ (L : List ℕ), (∀ x ∈ L, 1 ≤ x ∧ x ≤ r₁) →
                (L.map (beta_log (ℓ' + 2))).sum =
                A_log (ℓ' + 2) * conjPart L 1 +
                ∑ t ∈ Finset.Icc 2 (min (ℓ' + 2) r₁), A_log ((ℓ' + 2) / t) * conjPart L t := by
              intro L
              induction L with
              | nil => simp [conjPart]
              | cons a t iht =>
                intro hL
                have ha := hL a (by simp)
                have ht := iht (fun x hx => hL x (List.mem_cons_of_mem _ hx))
                simp only [List.map_cons, List.sum_cons, ht]
                unfold beta_log
                have hconj1 : conjPart (a :: t) 1 = 1 + conjPart t 1 := by
                  simp [conjPart, ha.1, add_comm]
                have hconjt : ∀ u, conjPart (a :: t) u = (if u ≤ a then 1 else 0) + conjPart t u := by
                  intro u; by_cases h : u ≤ a <;> simp [conjPart, h, add_comm]
                rw [hconj1, Nat.mul_add, Nat.mul_one]
                have hsum_t : ∑ u ∈ Finset.Icc 2 (min (ℓ' + 2) r₁),
                    A_log ((ℓ' + 2) / u) * conjPart (a :: t) u =
                    (∑ u ∈ Finset.Icc 2 (min a (ℓ' + 2)), A_log ((ℓ' + 2) / u)) +
                    ∑ u ∈ Finset.Icc 2 (min (ℓ' + 2) r₁), A_log ((ℓ' + 2) / u) * conjPart t u := by
                  simp_rw [hconjt, Nat.mul_add, Finset.sum_add_distrib]
                  congr 1
                  have hsub : Finset.Icc 2 (min a (ℓ' + 2)) ⊆ Finset.Icc 2 (min (ℓ' + 2) r₁) := by
                    intro u hu; simp only [Finset.mem_Icc] at hu ⊢
                    exact ⟨hu.1, le_min (le_trans hu.2 (min_le_right _ _)) (le_trans hu.2 (le_trans (min_le_left _ _) ha.2))⟩
                  symm
                  rw [← Finset.sum_subset hsub]
                  · refine Finset.sum_congr rfl fun u hu => ?_
                    have : u ≤ a := by simp only [Finset.mem_Icc] at hu; exact le_trans hu.2 (min_le_left _ _)
                    simp [this]
                  · intro u hu hnot
                    have : ¬ u ≤ a := by
                      intro hle; apply hnot; simp only [Finset.mem_Icc] at hu ⊢
                      exact ⟨hu.1, le_min hle (le_trans hu.2 (min_le_left _ _))⟩
                    simp [this]
                rw [hsum_t]; omega
            exact h1 r (fun x hx => ⟨(hbnd x hx).1, hmax_part x hx⟩)
          -- Apply IH to c_t for t = 1 (using c_1 = r.length ≤ k + 2) and t ≥ 2 (using ℓ/t < ℓ)
          have hc1_le : conjPart r 1 ≤ k + 2 := by
            have h1 : conjPart r 1 = r.length := by
              unfold conjPart
              rw [List.countP_eq_length.mpr (fun x hx => by simp [(hbnd x hx).1])]
            rw [h1]
            have hlen_le : rest.length ≤ rest.sum := by
              have hgen : ∀ L : List ℕ, (∀ x ∈ L, 1 ≤ x) → L.length ≤ L.sum := by
                intro L; induction L with
                | nil => intro _; simp
                | cons a t iht =>
                  intro hL; have := hL a (by simp)
                  have := iht (fun x hx => hL x (List.mem_cons_of_mem _ hx))
                  simp only [List.length_cons, List.sum_cons]; omega
              exact hgen rest (fun x hx => (hbnd x (by rw [hr_eq]; exact List.mem_cons_of_mem _ hx)).1)
            rw [hr_eq] at hsum ⊢
            simp only [List.length_cons, List.sum_cons] at hsum ⊢
            omega
          have hc1_pos : 1 ≤ conjPart r 1 := by
            have : conjPart r 1 = r.length := by
              unfold conjPart
              rw [List.countP_eq_length.mpr (fun x hx => by simp [(hbnd x hx).1])]
            omega
          have hih_c1 : F_rec (ℓ' + 2) (conjPart r 1) + beta_log (ℓ' + 2) (conjPart r 1) ≤
              A_log (ℓ' + 2) * conjPart r 1 := ihm _ (by omega) hc1_pos
          have hih_ct : ∀ t ∈ Finset.Icc 2 (min (ℓ' + 2) r₁),
              F_rec ((ℓ' + 2) / t) (conjPart r t) + beta_log ((ℓ' + 2) / t) (conjPart r t) ≤
              A_log ((ℓ' + 2) / t) * conjPart r t := by
            intro t ht
            have ht2 : 2 ≤ t := (Finset.mem_Icc.mp ht).1
            have htℓ : t ≤ ℓ' + 2 := le_trans (Finset.mem_Icc.mp ht).2 (min_le_left _ _)
            have htr1 : t ≤ r₁ := le_trans (Finset.mem_Icc.mp ht).2 (min_le_right _ _)
            have hct_pos : 1 ≤ conjPart r t := by
              rw [hr_eq]; unfold conjPart
              simp only [List.countP_cons, decide_eq_true_eq.mpr htr1, ↓reduceIte]; omega
            exact ihℓ ((ℓ' + 2) / t) (Nat.div_lt_self (by omega) (by omega))
              (conjPart r t) (Nat.div_pos htℓ (by omega)) hct_pos
          -- Hyperbola beta-comparison:
          -- beta_log (ℓ' + 2) (k + 3) ≤ beta_log (ℓ' + 2) (conjPart r 1) + ∑_{t=2}^{min ℓ r₁} beta_log (ℓ/t) (conjPart r t)
          have hbeta_ineq :
              beta_log (ℓ' + 2) (k + 3) ≤
                beta_log (ℓ' + 2) (conjPart r 1) +
                ∑ t ∈ Finset.Icc 2 (min (ℓ' + 2) r₁), beta_log ((ℓ' + 2) / t) (conjPart r t) := by
            unfold beta_log
            -- Cancel the leading A_log (ℓ' + 2) term
            suffices hsum_beta :
                ∑ j ∈ Finset.Icc 2 (min (k + 3) (ℓ' + 2)), A_log ((ℓ' + 2) / j) ≤
                (∑ j ∈ Finset.Icc 2 (min (conjPart r 1) (ℓ' + 2)), A_log ((ℓ' + 2) / j)) +
                ∑ t ∈ Finset.Icc 2 (min (ℓ' + 2) r₁),
                  ∑ u ∈ Finset.Icc 1 (min (conjPart r t) ((ℓ' + 2) / t)), A_log ((ℓ' + 2) / (t * u)) by
              have hrew : ∀ t ∈ Finset.Icc 2 (min (ℓ' + 2) r₁),
                  A_log ((ℓ' + 2) / t) +
                    ∑ u ∈ Finset.Icc 2 (min (conjPart r t) ((ℓ' + 2) / t)), A_log (((ℓ' + 2) / t) / u) =
                  ∑ u ∈ Finset.Icc 1 (min (conjPart r t) ((ℓ' + 2) / t)), A_log ((ℓ' + 2) / (t * u)) := by
                intro t ht
                have ht2 : 2 ≤ t := (Finset.mem_Icc.mp ht).1
                have htℓ : t ≤ ℓ' + 2 := le_trans (Finset.mem_Icc.mp ht).2 (min_le_left _ _)
                have htr1 : t ≤ r₁ := le_trans (Finset.mem_Icc.mp ht).2 (min_le_right _ _)
                have hct_pos : 1 ≤ conjPart r t := by
                  rw [hr_eq]; unfold conjPart
                  simp only [List.countP_cons, decide_eq_true_eq.mpr htr1, ↓reduceIte]; omega
                have hmin_pos : 1 ≤ min (conjPart r t) ((ℓ' + 2) / t) :=
                  le_min hct_pos (Nat.div_pos htℓ (by omega))
                have hsplit : Finset.Icc 1 (min (conjPart r t) ((ℓ' + 2) / t)) =
                    insert 1 (Finset.Icc 2 (min (conjPart r t) ((ℓ' + 2) / t))) := by
                  ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                rw [hsplit, Finset.sum_insert (by simp), mul_one]
                congr 1
                refine Finset.sum_congr rfl fun u _ => by rw [Nat.div_div_eq_div_mul]
              rw [Finset.sum_congr rfl hrew]
              omega
            -- If conjPart r 1 ≥ min (k + 3) (ℓ' + 2), the first sum already suffices!
            by_cases hc1_big : min (k + 3) (ℓ' + 2) ≤ conjPart r 1
            · have hsub : Finset.Icc 2 (min (k + 3) (ℓ' + 2)) ⊆
                  Finset.Icc 2 (min (conjPart r 1) (ℓ' + 2)) :=
                Finset.Icc_subset_Icc_right (by omega)
              exact le_trans (Finset.sum_le_sum_of_subset hsub) (Nat.le_add_right _ _)
            -- Otherwise c₁ < M := min (k + 3) (ℓ' + 2): use Young-diagram hyperbola count!
            let M := min (k + 3) (ℓ' + 2)
            let c₁ := conjPart r 1
            have hc1_lt_M : c₁ < M := by omega
            -- Split LHS into [2, c₁] and [c₁ + 1, M]; the [2, c₁] part cancels with the first RHS sum!
            have hIcc_split : Finset.Icc 2 M = Finset.Icc 2 c₁ ∪ Finset.Icc (c₁ + 1) M := by
              ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
            have hIcc_disj : Disjoint (Finset.Icc 2 c₁) (Finset.Icc (c₁ + 1) M) := by
              rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
            have hmin_c1 : min c₁ (ℓ' + 2) = c₁ := by omega
            rw [hIcc_split, Finset.sum_union hIcc_disj, hmin_c1]
            apply Nat.add_le_add_left
            -- Now we need: ∑_{K ∈ Icc (c₁+1) M} A_log ((ℓ'+2)/K) ≤ ∑_{t=2}^{min ℓ r₁} ∑_{u=1}^{min (c_t) (ℓ/t)} A_log ((ℓ'+2)/(t*u))
            -- Express RHS as sum over P = {(t, u) | 2 ≤ t ≤ min ℓ r₁, 1 ≤ u ≤ min (c_t) (ℓ/t)}
            let P : Finset (ℕ × ℕ) := (Finset.Icc 2 (min (ℓ' + 2) r₁)).sigma
              (fun t => Finset.Icc 1 (min (conjPart r t) ((ℓ' + 2) / t))) |>.image (fun s => (s.1, s.2))
            -- Better: define P directly as Finset.biUnion
            let Pset : Finset (ℕ × ℕ) := (Finset.Icc 2 (min (ℓ' + 2) r₁)).biUnion fun t =>
              (Finset.Icc 1 (min (conjPart r t) ((ℓ' + 2) / t))).image fun u => (t, u)
            have hRHS_eq :
                ∑ t ∈ Finset.Icc 2 (min (ℓ' + 2) r₁),
                  ∑ u ∈ Finset.Icc 1 (min (conjPart r t) ((ℓ' + 2) / t)), A_log ((ℓ' + 2) / (t * u)) =
                ∑ p ∈ Pset, A_log ((ℓ' + 2) / (p.1 * p.2)) := by
              rw [Finset.sum_biUnion (fun t₁ _ t₂ _ hne => Finset.disjoint_left.mpr fun p h1 h2 => by
                rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
                rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
                exact hne (Prod.mk.inj hEq).1.symm)]
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [Finset.sum_image (fun u₁ _ u₂ _ h => (Prod.mk.inj h).2)]
            rw [hRHS_eq]
            -- For every K ∈ Icc (c₁ + 1) M, at least K - c₁ cells in Pset have p.1 * p.2 ≤ K!
            have hcount : ∀ K ∈ Finset.Icc (c₁ + 1) M,
                K - c₁ ≤ (Pset.filter fun p => p.1 * p.2 ≤ K).card := by
              intro K hK
              have hK_le_m : K ≤ k + 3 := le_trans (Finset.mem_Icc.mp hK).2 (min_le_left _ _)
              have hK_le_ℓ : K ≤ ℓ' + 2 := le_trans (Finset.mem_Icc.mp hK).2 (min_le_right _ _)
              -- Sum of conjPart r t over t ∈ Icc 1 r₁ equals r.sum = k + 3
              have hconj_sum : ∑ t ∈ Finset.Icc 1 r₁, conjPart r t = k + 3 := by
                rw [← hsum]
                have hgen : ∀ L : List ℕ, (∀ x ∈ L, x ≤ r₁) →
                    ∑ t ∈ Finset.Icc 1 r₁, conjPart L t = L.sum := by
                  intro L; induction L with
                  | nil => intro _; simp [conjPart]
                  | cons a t iht =>
                    intro hL
                    have ha := hL a (by simp)
                    have hcon : ∀ u, conjPart (a :: t) u = (if u ≤ a then 1 else 0) + conjPart t u := by
                      intro u; by_cases h : u ≤ a <;> simp [conjPart, h, add_comm]
                    simp_rw [hcon, Finset.sum_add_distrib, iht (fun x hx => hL x (List.mem_cons_of_mem _ hx)),
                      List.sum_cons]
                    congr 1
                    rw [← Finset.card_filter]
                    have heq : (Finset.Icc 1 r₁).filter (fun u => u ≤ a) = Finset.Icc 1 a := by
                      ext u; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
                    rw [heq, Nat.card_Icc]; omega
                exact hgen r hmax_part
              have hconj_anti : ∀ t₁ t₂, 1 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ r₁ → conjPart r t₂ ≤ conjPart r t₁ := by
                intro t₁ t₂ _ h12 _
                unfold conjPart
                exact List.countP_mono_left fun x _ hx => by
                  simp only [decide_eq_true_eq] at hx ⊢; omega
              have hhyp := young_hyperbola_count r₁ (k + 3) K (conjPart r) hconj_anti hconj_sum hK_le_m
              -- Split t = 1 from t ∈ Icc 2 r₁
              have hsplit1 : Finset.Icc 1 r₁ = insert 1 (Finset.Icc 2 r₁) := by
                ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hsplit1, Finset.sum_insert (by simp), Nat.div_one] at hhyp
              have hmin1 : min (conjPart r 1) K = c₁ := by
                have : c₁ < K := (Finset.mem_Icc.mp hK).1
                exact min_eq_left (le_of_lt this)
              rw [hmin1] at hhyp
              -- Every (t, u) with 2 ≤ t ≤ r₁ and 1 ≤ u ≤ min (c_t) (K / t) lies in Pset with t * u ≤ K
              have hsub_P : ((Finset.Icc 2 r₁).biUnion fun t =>
                  (Finset.Icc 1 (min (conjPart r t) (K / t))).image fun u => (t, u)) ⊆
                  Pset.filter fun p => p.1 * p.2 ≤ K := by
                intro p hp
                rcases Finset.mem_biUnion.mp hp with ⟨t, ht, hpimg⟩
                rcases Finset.mem_image.mp hpimg with ⟨u, hu, rfl⟩
                have ht2 := (Finset.mem_Icc.mp ht).1
                have htr1 := (Finset.mem_Icc.mp ht).2
                have hu1 := (Finset.mem_Icc.mp hu).1
                have humin := (Finset.mem_Icc.mp hu).2
                have hu_div : u ≤ K / t := le_trans humin (min_le_right _ _)
                have htu_le_K : t * u ≤ K := by
                  have := (Nat.le_div_iff_mul_le (by omega : 0 < t)).mp hu_div
                  linarith
                have ht_le_ℓ : t ≤ ℓ' + 2 := by
                  have : t ≤ t * u := Nat.le_mul_of_pos_right t (by omega)
                  omega
                have hu_div_ℓ : u ≤ (ℓ' + 2) / t :=
                  le_trans hu_div (Nat.div_le_div_right hK_le_ℓ)
                refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨t,
                  Finset.mem_Icc.mpr ⟨ht2, le_min ht_le_ℓ htr1⟩,
                  Finset.mem_image.mpr ⟨u, Finset.mem_Icc.mpr ⟨hu1,
                    le_min (le_trans humin (min_le_left _ _)) hu_div_ℓ⟩, rfl⟩⟩, htu_le_K⟩
              have hcard_lhs : ((Finset.Icc 2 r₁).biUnion fun t =>
                  (Finset.Icc 1 (min (conjPart r t) (K / t))).image fun u => (t, u)).card =
                  ∑ t ∈ Finset.Icc 2 r₁, min (conjPart r t) (K / t) := by
                rw [Finset.card_biUnion (fun t₁ _ t₂ _ hne => Finset.disjoint_left.mpr fun p h1 h2 => by
                  rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
                  rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
                  exact hne (Prod.mk.inj hEq).1.symm)]
                refine Finset.sum_congr rfl fun t _ => ?_
                have hcard_Icc : (Finset.Icc 1 (min (conjPart r t) (K / t))).card = min (conjPart r t) (K / t) := by
                  simp [Nat.card_Icc]
                rw [Finset.card_image_of_injective _ (fun u₁ u₂ h => (Prod.mk.inj h).2), hcard_Icc]
              have hle_card := Finset.card_le_card hsub_P
              rw [hcard_lhs] at hle_card
              omega
            -- Sort Pset by nondecreasing product p.1 * p.2 and match term-by-term!
            let L_P : List (ℕ × ℕ) := Pset.toList.mergeSort (fun p q => decide (p.1 * p.2 ≤ q.1 * q.2))
            have hLP_perm : L_P.Perm Pset.toList := List.mergeSort_perm _ _
            have hLP_sort : L_P.Pairwise (fun p q => p.1 * p.2 ≤ q.1 * q.2) := by
              have hpw := List.pairwise_mergeSort (le := fun p q : ℕ × ℕ => decide (p.1 * p.2 ≤ q.1 * q.2))
                (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
                (by intro a b; by_cases h : a.1 * a.2 ≤ b.1 * b.2 <;> simp [h]; omega) Pset.toList
              exact hpw.imp fun h => decide_eq_true_eq.mp h
            have hLP_len : M - c₁ ≤ L_P.length := by
              rw [hLP_perm.length_eq, Finset.length_toList]
              have hM := hcount M (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
              exact le_trans hM (Finset.card_le_card (Finset.filter_subset _ _))
            -- For each i < M - c₁, the i-th element of L_P has product ≤ c₁ + 1 + i
            have hLP_ith : ∀ (i : ℕ) (hi : i < M - c₁),
                let p := L_P[i]'(lt_of_lt_of_le hi hLP_len)
                p.1 * p.2 ≤ c₁ + 1 + i := by
              intro i hi
              by_contra hgt
              push Not at hgt
              -- Every element at index ≥ i has product ≥ L_P[i] > c₁ + 1 + i, so at most i elements have product ≤ c₁ + 1 + i
              have hK_mem : c₁ + 1 + i ∈ Finset.Icc (c₁ + 1) M := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              have hcnt := hcount (c₁ + 1 + i) hK_mem
              have hle_i : (Pset.filter fun p => p.1 * p.2 ≤ c₁ + 1 + i).card ≤ i := by
                have h1 : (Pset.filter fun p => p.1 * p.2 ≤ c₁ + 1 + i).card =
                    L_P.countP (fun p => decide (p.1 * p.2 ≤ c₁ + 1 + i)) := by
                  rw [hLP_perm.countP_eq, List.countP_eq_length_filter]
                  have hperm_f : (Pset.filter fun p => p.1 * p.2 ≤ c₁ + 1 + i).toList.Perm
                      (Pset.toList.filter fun p => decide (p.1 * p.2 ≤ c₁ + 1 + i)) := by
                    rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) ((Finset.nodup_toList _).filter _)]
                    intro x; simp
                  rw [← hperm_f.length_eq, Finset.length_toList]
                rw [h1]
                -- Elements of L_P at index ≥ i fail the predicate
                have htake : L_P.countP (fun p => decide (p.1 * p.2 ≤ c₁ + 1 + i)) ≤
                    (L_P.take i).length := by
                  conv_lhs => rw [← List.take_append_drop i L_P]
                  rw [List.countP_append]
                  have hdrop0 : (L_P.drop i).countP (fun p => decide (p.1 * p.2 ≤ c₁ + 1 + i)) = 0 := by
                    rw [List.countP_eq_zero]
                    intro q hq
                    rw [List.mem_iff_getElem] at hq
                    rcases hq with ⟨j, hj, rfl⟩
                    simp only [List.getElem_drop, decide_eq_true_eq, not_le]
                    have hle_q : (L_P[i]'(lt_of_lt_of_le hi hLP_len)).1 * (L_P[i]'(lt_of_lt_of_le hi hLP_len)).2 ≤
                        (L_P[i + j]'(by rw [List.length_drop] at hj; omega)).1 *
                        (L_P[i + j]'(by rw [List.length_drop] at hj; omega)).2 := by
                      by_cases hj0 : j = 0
                      · subst hj0; exact le_rfl
                      · exact List.pairwise_iff_getElem.mp hLP_sort i (i + j) _ _ (by omega)
                    omega
                  rw [hdrop0, add_zero]
                  exact List.countP_le_length
                rw [List.length_take] at htake
                omega
              omega
            -- Sum over i ∈ range (M - c₁)
            have hsum_P : ∑ p ∈ Pset, A_log ((ℓ' + 2) / (p.1 * p.2)) =
                (L_P.map fun p => A_log ((ℓ' + 2) / (p.1 * p.2))).sum := by
              rw [(hLP_perm.map _).sum_eq, sum_map_toList]
            rw [hsum_P]
            have htake_le : ((L_P.take (M - c₁)).map fun p => A_log ((ℓ' + 2) / (p.1 * p.2))).sum ≤
                (L_P.map fun p => A_log ((ℓ' + 2) / (p.1 * p.2))).sum := by
              conv_rhs => rw [← List.take_append_drop (M - c₁) L_P, List.map_append, List.sum_append]
              exact Nat.le_add_right _ _
            refine le_trans ?_ htake_le
            -- Match Finset.Icc (c₁ + 1) M with Fin (M - c₁)
            have hLHS_fin : ∑ j ∈ Finset.Icc (c₁ + 1) M, A_log ((ℓ' + 2) / j) =
                ∑ i : Fin (M - c₁), A_log ((ℓ' + 2) / (c₁ + 1 + i.val)) := by
              symm
              refine Finset.sum_bij (fun i _ => c₁ + 1 + i.val) ?_ ?_ ?_ ?_
              · intro i _; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              · intro i₁ _ i₂ _ h; exact Fin.ext (by omega)
              · intro j hj
                exact ⟨⟨j - (c₁ + 1), by simp only [Finset.mem_Icc] at hj; omega⟩,
                  Finset.mem_univ _, by simp only [Finset.mem_Icc] at hj; dsimp only; omega⟩
              · intro _ _; rfl
            have hRHS_fin : ((L_P.take (M - c₁)).map fun p => A_log ((ℓ' + 2) / (p.1 * p.2))).sum =
                ∑ i : Fin (M - c₁),
                  A_log ((ℓ' + 2) / ((L_P[i.val]'(lt_of_lt_of_le i.isLt hLP_len)).1 *
                    (L_P[i.val]'(lt_of_lt_of_le i.isLt hLP_len)).2)) := by
              rw [List.sum_eq_foldl]
              -- Use Fin.sum_univ_def / List.sum_ofFn
              have hofFn : (L_P.take (M - c₁)).map (fun p => A_log ((ℓ' + 2) / (p.1 * p.2))) =
                  List.ofFn (fun i : Fin (M - c₁) =>
                    A_log ((ℓ' + 2) / ((L_P[i.val]'(lt_of_lt_of_le i.isLt hLP_len)).1 *
                      (L_P[i.val]'(lt_of_lt_of_le i.isLt hLP_len)).2))) := by
                refine List.ext_getElem ?_ ?_
                · simp [List.length_take, Nat.min_eq_left hLP_len]
                · intro i h1 h2
                  simp [List.getElem_take]
              rw [← List.sum_eq_foldl, hofFn, List.sum_ofFn]
            rw [hLHS_fin, hRHS_fin]
            refine Finset.sum_le_sum fun i _ => ?_
            have hprod_le := hLP_ith i.val i.isLt
            have hprod_pos : 0 < (L_P[i.val]'(lt_of_lt_of_le i.isLt hLP_len)).1 *
                (L_P[i.val]'(lt_of_lt_of_le i.isLt hLP_len)).2 := by
              have hmemP : L_P[i.val]'(lt_of_lt_of_le i.isLt hLP_len) ∈ Pset :=
                Finset.mem_toList.mp (hLP_perm.subset (List.getElem_mem _))
              rcases Finset.mem_biUnion.mp hmemP with ⟨t, ht, himg⟩
              rcases Finset.mem_image.mp himg with ⟨u, hu, hEq⟩
              have ht2 := (Finset.mem_Icc.mp ht).1
              have hu1 := (Finset.mem_Icc.mp hu).1
              rw [← hEq]; exact Nat.mul_pos (by omega) (by omega)
            exact A_log_mono (Nat.div_le_div_left hprod_le hprod_pos)
          -- Put everything together!
          have hIcc1 : Finset.Icc 1 (min (ℓ' + 2) r₁) = insert 1 (Finset.Icc 2 (min (ℓ' + 2) r₁)) := by
            ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc1, Finset.sum_insert (by simp), Nat.div_one]
          have hsum_ct := Finset.sum_le_sum hih_ct
          rw [Finset.sum_add_distrib] at hsum_ct
          omega
        -- Finally show F_rec (ℓ' + 2) (k + 3) + beta_log (ℓ' + 2) (k + 3) ≤ A_log (ℓ' + 2) * (k + 3)
        have hF_le : F_rec (ℓ' + 2) (k + 3) ≤ A_log (ℓ' + 2) * (k + 3) - beta_log (ℓ' + 2) (k + 3) :=
          F_rec_le_of_forall ℓ' k _ (by omega) fun r hr r₁ rest hr_eq hr1 hlen => by
            have := hpart_bound r hr r₁ rest hr_eq hr1 hlen; omega
        omega

/-! ### 8. Step 4: General FRS Achievability from `C_BL` / `F(ℓ, M)` (eq. (11)) -/

/-- General bridge from a `C_BL(ℓ, M) ≤ B` bound to `IsFRSListRecoverable` for any valid FRS code
with `s ≥ M - 1` and radius `ρ < 1 - (ℓ + B * R * s / (s - M + 2)) / M`. -/
theorem frs_list_recoverable_of_cbl_bound {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {s n k ℓ M : ℕ} {γ : F} {α : Fin n → F} (hV : ValidFRS F s n k γ α)
    (hℓM : ℓ < M) (hM2 : 2 ≤ M) (hs : M - 1 ≤ s) (R : ℝ)
    (hk_le : (k : ℝ) ≤ R * (s : ℝ) * (n : ℝ))
    (B : ℝ) (hB_pos : 0 < B)
    (hCBL : ∀ (S : Finset (Polynomial F)) (hS_deg : ∀ f ∈ S, f ∈ Polynomial.degreeLT F k)
      (p₀ : Polynomial F) (hp₀ : p₀ ∈ S), S.card = M →
      ∀ (N : ℕ) (K : Fin N → Submodule F (affDiffSpan F S)) (w : Fin N → ℝ),
        letI : FiniteDimensional F (Polynomial.degreeLT F k) := finiteDimensional_degreeLT F k
        letI : FiniteDimensional F (affDiffSpan F S) :=
          Submodule.finiteDimensional_of_le (affDiffSpan_le_degreeLT hS_deg)
        BLFeasible K w →
        ∑ i : Fin N, w i *
          (deltaEll ℓ (S.attach.image fun f => (⟨f.val - p₀, Submodule.subset_span ⟨f.val, f.property, p₀, hp₀, rfl⟩⟩ : affDiffSpan F S)) (K i) : ℝ) ≤ B)
    (ρ : ℝ)
    (hρ : ρ ≤ 1 - ((ℓ : ℝ) + B * R * (s : ℝ) / ((s + 2 - M : ℕ) : ℝ)) / (M : ℝ)) :
    IsFRSListRecoverable F s n k γ α ρ ℓ (M - 1) := by
  classical
  have hB_nonneg : 0 ≤ B := le_of_lt hB_pos
  intro Slist hSlist Mset hMdeg hMmiss
  by_contra hgt
  push Not at hgt
  have hM_le : M ≤ Mset.card := by omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hM_le
  have hS_deg : ∀ f ∈ S, f ∈ Polynomial.degreeLT F k := fun f hf => hMdeg f (hS_sub hf)
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p₀, hp₀⟩ := hS_ne
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hV.hn
  by_cases hk1 : k = 1
  · subst hk1
    have hhit := lemma_wronskian_k_eq_one hV S hS_deg Slist hSlist
    have hmiss_sum : (M : ℝ) * (n : ℝ) - (ℓ : ℝ) * (n : ℝ) ≤
        ∑ f ∈ S, (frsMissCount (frsCodeword (s := s) γ α f) Slist : ℝ) := by
      have hadd : ∑ f ∈ S, (frsMissCount (frsCodeword (s := s) γ α f) Slist : ℝ) +
          ((∑ f ∈ S, frsHitCount (frsCodeword (s := s) γ α f) Slist : ℕ) : ℝ) = (M : ℝ) * (n : ℝ) := by
        rw [Nat.cast_sum, ← Finset.sum_add_distrib]
        have h1 : ∀ f ∈ S, (frsMissCount (frsCodeword (s := s) γ α f) Slist : ℝ) +
            (frsHitCount (frsCodeword (s := s) γ α f) Slist : ℝ) = (n : ℝ) := fun f _ => by
          exact_mod_cast frsMissCount_add_frsHitCount (frsCodeword (s := s) γ α f) Slist
        rw [Finset.sum_congr rfl h1, Finset.sum_const, hS_card, nsmul_eq_mul]
      have hhit_r : ((∑ f ∈ S, frsHitCount (frsCodeword (s := s) γ α f) Slist : ℕ) : ℝ) ≤ (ℓ : ℝ) * (n : ℝ) := by
        exact_mod_cast hhit
      linarith
    have hmiss_ub : ∑ f ∈ S, (frsMissCount (frsCodeword (s := s) γ α f) Slist : ℝ) ≤ (M : ℝ) * (ρ * (n : ℝ)) := by
      calc
        _ ≤ ∑ _f ∈ S, (ρ * (n : ℝ)) := Finset.sum_le_sum fun f hf => hMmiss f (hS_sub hf)
        _ = (M : ℝ) * (ρ * (n : ℝ)) := by rw [Finset.sum_const, hS_card, nsmul_eq_mul]
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hV.hs
    have hR_pos : 0 < R := by
      have h1 : (1 : ℝ) ≤ R * (s : ℝ) * (n : ℝ) := by simpa using hk_le
      have hsn : (0 : ℝ) < (s : ℝ) * (n : ℝ) := mul_pos hs_pos hn_pos
      nlinarith
    have hden_pos : (0 : ℝ) < ((s + 2 - M : ℕ) : ℝ) := by
      have : 1 ≤ s + 2 - M := by omega
      exact_mod_cast this
    have hBR_pos : 0 < B * R * (s : ℝ) / ((s + 2 - M : ℕ) : ℝ) := by positivity
    have hρ_lt : ρ < 1 - (ℓ : ℝ) / (M : ℝ) := by
      have hdiv_pos : 0 < (B * R * (s : ℝ) / ((s + 2 - M : ℕ) : ℝ)) / (M : ℝ) := div_pos hBR_pos hM_pos
      linarith [show ((ℓ : ℝ) + B * R * (s : ℝ) / ((s + 2 - M : ℕ) : ℝ)) / (M : ℝ) =
        (ℓ : ℝ) / (M : ℝ) + (B * R * (s : ℝ) / ((s + 2 - M : ℕ) : ℝ)) / (M : ℝ) by ring]
    have : (M : ℝ) * (ρ * (n : ℝ)) < (M : ℝ) * (n : ℝ) - (ℓ : ℝ) * (n : ℝ) := by
      have h1 : (M : ℝ) * ρ < (M : ℝ) - (ℓ : ℝ) := by
        have := mul_lt_mul_of_pos_left hρ_lt hM_pos
        have hmul : (M : ℝ) * (1 - (ℓ : ℝ) / (M : ℝ)) = (M : ℝ) - (ℓ : ℝ) := by field_simp
        linarith
      nlinarith
    linarith
  · -- k ≥ 2: apply Lemma 1 (Wronskian)
    have hk2 : 2 ≤ k := by have := hV.hk_pos; omega
    -- d₀ = finrank (affDiffSpan F S) ≤ S.card - 1 = M - 1 ≤ s
    have hd₀_le : finrank F (affDiffSpan F S) ≤ M - 1 := by
      haveI : FiniteDimensional F (Polynomial.degreeLT F k) := finiteDimensional_degreeLT F k
      haveI : FiniteDimensional F (affDiffSpan F S) :=
        Submodule.finiteDimensional_of_le (affDiffSpan_le_degreeLT hS_deg)
      have hspan : affDiffSpan F S = Submodule.span F (((S.erase p₀).image (· - p₀) : Finset _) : Set _) := by
        apply le_antisymm
        · rw [affDiffSpan, Submodule.span_le]
          rintro v ⟨p, hp, q, hq, rfl⟩
          have hmem : ∀ x ∈ S, x - p₀ ∈ Submodule.span F (((S.erase p₀).image (· - p₀) : Finset _) : Set _) := by
            intro x hx
            by_cases hxp : x = p₀
            · subst hxp; simp
            · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hxp, hx⟩)))
          rw [show p - q = (p - p₀) - (q - p₀) by abel]
          exact Submodule.sub_mem _ (hmem p hp) (hmem q hq)
        · rw [Submodule.span_le]
          intro v hv
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨p, hp, rfl⟩
          exact Submodule.subset_span ⟨p, (Finset.mem_erase.mp hp).2, p₀, hp₀, rfl⟩
      rw [hspan]
      let T : Finset (Polynomial F) := (S.erase p₀).image (· - p₀)
      calc
        finrank F (Submodule.span F (T : Set (Polynomial F)))
            ≤ T.card := by
              simpa [Fintype.card_coe] using finrank_span_le_card (R := F) (T : Set (Polynomial F))
        _ ≤ (S.erase p₀).card := Finset.card_image_le
        _ = M - 1 := by rw [Finset.card_erase_of_mem hp₀, hS_card]
    have hs_ge : finrank F (affDiffSpan F S) ≤ s := le_trans hd₀_le hs
    obtain ⟨_, f, hfS, hf_miss⟩ :=
      lemma_wronskian_hit_miss_bound hV hk2 S hS_deg p₀ hp₀ hs_ge B (hCBL S hS_deg p₀ hp₀ hS_card) Slist hSlist
    have hf_ub := hMmiss f (hS_sub hfS)
    -- Strict inequality: (k - 1) < k ≤ R * s * n, and s - d₀ + 1 ≥ s + 2 - M ≥ 1
    have hden_le : ((s + 2 - M : ℕ) : ℝ) ≤ ((s - finrank F (affDiffSpan F S) + 1 : ℕ) : ℝ) := by
      have : s + 2 - M ≤ s - finrank F (affDiffSpan F S) + 1 := by omega
      exact_mod_cast this
    have hden_pos : (0 : ℝ) < ((s + 2 - M : ℕ) : ℝ) := by
      have : 1 ≤ s + 2 - M := by omega
      exact_mod_cast this
    have hk1_lt : ((k - 1 : ℕ) : ℝ) < R * (s : ℝ) * (n : ℝ) := by
      have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_sub hV.hk_pos
      linarith
    have hfrac_le : ((k - 1 : ℕ) : ℝ) / ((s - finrank F (affDiffSpan F S) + 1 : ℕ) : ℝ) * B ≤
        B * R * (s : ℝ) / ((s + 2 - M : ℕ) : ℝ) * (n : ℝ) := by
      have h1 : ((k - 1 : ℕ) : ℝ) / ((s - finrank F (affDiffSpan F S) + 1 : ℕ) : ℝ) ≤
          ((k - 1 : ℕ) : ℝ) / ((s + 2 - M : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_pos hden_le
      have h2 : ((k - 1 : ℕ) : ℝ) / ((s + 2 - M : ℕ) : ℝ) ≤ R * (s : ℝ) * (n : ℝ) / ((s + 2 - M : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (le_of_lt hk1_lt) (le_of_lt hden_pos)
      have h3 := mul_le_mul_of_nonneg_right (le_trans h1 h2) hB_nonneg
      linarith [show R * (s : ℝ) * (n : ℝ) / ((s + 2 - M : ℕ) : ℝ) * B =
        B * R * (s : ℝ) / ((s + 2 - M : ℕ) : ℝ) * (n : ℝ) by ring]
    have hstrict : ((k - 1 : ℕ) : ℝ) / ((s - finrank F (affDiffSpan F S) + 1 : ℕ) : ℝ) * B <
        B * R * (s : ℝ) / ((s + 2 - M : ℕ) : ℝ) * (n : ℝ) := by
      have h1 : ((k - 1 : ℕ) : ℝ) / ((s - finrank F (affDiffSpan F S) + 1 : ℕ) : ℝ) ≤
          ((k - 1 : ℕ) : ℝ) / ((s + 2 - M : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_pos hden_le
      have h2 : ((k - 1 : ℕ) : ℝ) / ((s + 2 - M : ℕ) : ℝ) < R * (s : ℝ) * (n : ℝ) / ((s + 2 - M : ℕ) : ℝ) :=
        div_lt_div_of_pos_right hk1_lt hden_pos
      have h3 := mul_lt_mul_of_pos_right (lt_of_le_of_lt h1 h2) hB_pos
      linarith [show R * (s : ℝ) * (n : ℝ) / ((s + 2 - M : ℕ) : ℝ) * B =
        B * R * (s : ℝ) / ((s + 2 - M : ℕ) : ℝ) * (n : ℝ) by ring]
    rw [hS_card] at hf_miss
    have h1 : (1 - ((ℓ : ℝ) + B * R * (s : ℝ) / ((s + 2 - M : ℕ) : ℝ)) / (M : ℝ)) * (n : ℝ) <
        (n : ℝ) - ((ℓ : ℝ) * (n : ℝ) + ((k - 1 : ℕ) : ℝ) / ((s - finrank F (affDiffSpan F S) + 1 : ℕ) : ℝ) * B) / (M : ℝ) := by
      have hdiv_lt : ((ℓ : ℝ) * (n : ℝ) + ((k - 1 : ℕ) : ℝ) / ((s - finrank F (affDiffSpan F S) + 1 : ℕ) : ℝ) * B) / (M : ℝ) <
          ((ℓ : ℝ) + B * R * (s : ℝ) / ((s + 2 - M : ℕ) : ℝ)) / (M : ℝ) * (n : ℝ) := by
        have : ((ℓ : ℝ) + B * R * (s : ℝ) / ((s + 2 - M : ℕ) : ℝ)) / (M : ℝ) * (n : ℝ) =
            ((ℓ : ℝ) * (n : ℝ) + B * R * (s : ℝ) / ((s + 2 - M : ℕ) : ℝ) * (n : ℝ)) / (M : ℝ) := by ring
        rw [this]
        exact div_lt_div_of_pos_right (by linarith) hM_pos
      linarith [show (1 - ((ℓ : ℝ) + B * R * (s : ℝ) / ((s + 2 - M : ℕ) : ℝ)) / (M : ℝ)) * (n : ℝ) =
        (n : ℝ) - ((ℓ : ℝ) + B * R * (s : ℝ) / ((s + 2 - M : ℕ) : ℝ)) / (M : ℝ) * (n : ℝ) by ring]
    have h2 : ρ * (n : ℝ) ≤ (1 - ((ℓ : ℝ) + B * R * (s : ℝ) / ((s + 2 - M : ℕ) : ℝ)) / (M : ℝ)) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hρ (le_of_lt hn_pos)
    linarith

/-- **Theorem 2 (`thm:delta-bl`), Part 3 (General FRS Achievability, eq. (11))**:
For all `ℓ, a ≥ 2` (`M = ℓ^a`) and `0 < R < (a - 1) / a`:
`1 - ℓ / M - (A_ℓ - β_{ℓ,M} / M) * R ≤ 1 - (ℓ + F(ℓ, M) * R) / M ≤ ρ*(R, ℓ, a)`. -/
theorem theorem_delta_bl_frs_achievability (ℓ a : ℕ) (hℓ : 2 ≤ ℓ) (ha : 2 ≤ a)
    (R : ℝ) (hR0 : 0 < R) :
    let M := ℓ ^ a
    1 - (ℓ : ℝ) / (M : ℝ) - ((A_log ℓ : ℝ) - (beta_log ℓ M : ℝ) / (M : ℝ)) * R ≤
      1 - ((ℓ : ℝ) + (F_rec ℓ M : ℝ) * R) / (M : ℝ) ∧
    1 - ((ℓ : ℝ) + (F_rec ℓ M : ℝ) * R) / (M : ℝ) ≤ rhoStar R ℓ a := by
  intro M
  have hM2 : 2 ≤ M := by
    have : 2 ^ 2 ≤ ℓ ^ a := le_trans (Nat.pow_le_pow_left hℓ 2) (Nat.pow_le_pow_right (by omega) ha)
    omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hℓM : ℓ < M := by
    calc ℓ = ℓ ^ 1 := (pow_one ℓ).symm
      _ < ℓ ^ a := Nat.pow_lt_pow_right (by omega) (by omega)
  constructor
  · -- Linear bound from Part 2
    have hlin := theorem_delta_bl_linear ℓ M (by omega) (by omega)
    have hlin_r : (F_rec ℓ M : ℝ) + (beta_log ℓ M : ℝ) ≤ (A_log ℓ : ℝ) * (M : ℝ) := by
      exact_mod_cast hlin
    have hF_le : (F_rec ℓ M : ℝ) / (M : ℝ) ≤ (A_log ℓ : ℝ) - (beta_log ℓ M : ℝ) / (M : ℝ) := by
      rw [div_le_iff₀ hM_pos]
      have : ((A_log ℓ : ℝ) - (beta_log ℓ M : ℝ) / (M : ℝ)) * (M : ℝ) =
          (A_log ℓ : ℝ) * (M : ℝ) - (beta_log ℓ M : ℝ) := by field_simp
      linarith
    have hmul := mul_le_mul_of_nonneg_right hF_le (le_of_lt hR0)
    have heq : 1 - ((ℓ : ℝ) + (F_rec ℓ M : ℝ) * R) / (M : ℝ) =
        1 - (ℓ : ℝ) / (M : ℝ) - (F_rec ℓ M : ℝ) / (M : ℝ) * R := by ring
    linarith
  · -- Asymptotic FRS achievability from Part 1 + Lemma 1
    let B_val : ℝ := 1 - ((ℓ : ℝ) + (F_rec ℓ M : ℝ) * R) / (M : ℝ)
    by_cases hB0 : B_val ≤ 0
    · -- rhoStar ≥ 0 whenever AchievableRadii is nonempty or empty
      have hnonneg : 0 ≤ rhoStar R ℓ a := by
        by_cases hne : (AchievableRadii R ℓ a).Nonempty
        · obtain ⟨x, hx⟩ := hne
          exact le_trans hx.1 (le_csSup (achievableRadii_bddAbove R ℓ a) hx)
        · rw [rhoStar, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
      exact le_trans hB0 hnonneg
    push Not at hB0
    have hB_le1 : B_val ≤ 1 := by
      dsimp only [B_val]
      have : 0 ≤ ((ℓ : ℝ) + (F_rec ℓ M : ℝ) * R) / (M : ℝ) := by positivity
      linarith
    have hmin_eq : min B_val 1 = B_val := min_eq_left hB_le1
    change B_val ≤ rhoStar R ℓ a
    rw [← hmin_eq]
    apply le_rhoStar_of_forall_lt (le_of_lt hB0)
    intro ρ hρ0 hρ_lt hρ1
    refine ⟨hρ0, hρ1, ?_⟩
    have hF_pos : (0 : ℝ) < (F_rec ℓ M : ℝ) := by
      have : 1 ≤ F_rec ℓ M := le_trans (by omega : 1 ≤ M - 1) (F_rec_ge_sub_one ℓ M (by omega))
      exact_mod_cast this
    -- Choose s₀ large enough so that F(ℓ, M) * R * (M - 2) / (M * (s - M + 2)) ≤ B_val - ρ
    let gap := B_val - ρ
    have hgap : 0 < gap := by dsimp only [gap]; linarith
    obtain ⟨S0, hS0⟩ := exists_nat_gt ((F_rec ℓ M : ℝ) * R * ((M - 2 : ℕ) : ℝ) / ((M : ℝ) * gap))
    refine ⟨S0 + M, fun s hs => ⟨1, fun n hn F _ _ _ γ α hV => ?_⟩⟩
    have hs_ge : M - 1 ≤ s := by omega
    have hden_pos : (0 : ℝ) < ((s + 2 - M : ℕ) : ℝ) := by
      have : 1 ≤ s + 2 - M := by omega
      exact_mod_cast this
    have hρ_le : ρ ≤ 1 - ((ℓ : ℝ) + (F_rec ℓ M : ℝ) * R * (s : ℝ) / ((s + 2 - M : ℕ) : ℝ)) / (M : ℝ) := by
      have hs_eq : (s : ℝ) = ((s + 2 - M : ℕ) : ℝ) + ((M - 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : s = (s + 2 - M) + (M - 2))
      have hdiff_eq : (1 - ((ℓ : ℝ) + (F_rec ℓ M : ℝ) * R) / (M : ℝ)) -
          (1 - ((ℓ : ℝ) + (F_rec ℓ M : ℝ) * R * (s : ℝ) / ((s + 2 - M : ℕ) : ℝ)) / (M : ℝ)) =
          (F_rec ℓ M : ℝ) * R * ((M - 2 : ℕ) : ℝ) / ((M : ℝ) * ((s + 2 - M : ℕ) : ℝ)) := by
        rw [hs_eq]; field_simp; ring
      have hS0_lt : (S0 : ℝ) < ((s + 2 - M : ℕ) : ℝ) := by exact_mod_cast (by omega : S0 < s + 2 - M)
      have hsmall : (F_rec ℓ M : ℝ) * R * ((M - 2 : ℕ) : ℝ) / ((M : ℝ) * ((s + 2 - M : ℕ) : ℝ)) < gap := by
        have h1 : (F_rec ℓ M : ℝ) * R * ((M - 2 : ℕ) : ℝ) / ((M : ℝ) * gap) < ((s + 2 - M : ℕ) : ℝ) :=
          lt_trans hS0 hS0_lt
        have h2 := (div_lt_iff₀ (mul_pos hM_pos hgap)).mp h1
        rw [div_lt_iff₀ (mul_pos hM_pos hden_pos)]
        linarith
      dsimp only [B_val, gap] at hsmall ⊢
      linarith
    exact frs_list_recoverable_of_cbl_bound hV hℓM hM2 hs_ge R
      (Nat.floor_le (by positivity)) (F_rec ℓ M : ℝ) hF_pos
      (fun S hS_deg p₀ hp₀ hScard N K w hBL => by
        letI : FiniteDimensional F (Polynomial.degreeLT F ⌊R * (s : ℝ) * (n : ℝ)⌋₊) :=
          finiteDimensional_degreeLT F ⌊R * (s : ℝ) * (n : ℝ)⌋₊
        letI : FiniteDimensional F (affDiffSpan F S) :=
          Submodule.finiteDimensional_of_le (affDiffSpan_le_degreeLT hS_deg)
        let g : S → affDiffSpan F S := fun f =>
          ⟨f.val - p₀, Submodule.subset_span ⟨f.val, f.property, p₀, hp₀, rfl⟩⟩
        have hg_inj : Function.Injective g := fun a b h =>
          Subtype.ext (sub_left_injective (Subtype.mk.inj h))
        let S' : Finset (affDiffSpan F S) := S.attach.image g
        have hcard_sub : S'.card = M := by
          dsimp only [S']
          rw [Finset.card_image_of_injective _ hg_inj, Finset.card_attach, hScard]
        have hbound := theorem_delta_bl_bound ℓ (by omega) S' K w hBL
        rwa [hcard_sub] at hbound)
      ρ hρ_le

end

end InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoff
