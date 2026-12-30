import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.FlagPerturbation

/-!
# Explicit Multi-Block Flag Perturbation, Divergence Bound, and Full Support (Theorem 1(c))

This module completes the first two parts of Theorem 1(c):
- `thm_div_bound`: for any stationary capacity-achieving `P`, blocklength `n ≥ 1`, and test law
  `ν_Π`, `AbsCont V_Π (P.outDist n)` and `D(V_Π ‖ P.outDist n) ≤ n * C_TD - F_block ν_Π + 10`.
- `thm_convergence_c_full_support`: `0 < (P.outDist n).pmf y` for all `n ≥ 1` and `y : Fin n → Bool`.
-/

open scoped BigOperators
open InfoTheory

namespace InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket

/-! ### 1. Explicit Multi-Block Concatenation and Joining -/

/-- Reindexing a `ProbDist (Fin a → Bool)` along `h : a = b`. -/
noncomputable def reindexDist {a b : ℕ} (h : a = b) (P : ProbDist (Fin a → Bool)) :
    ProbDist (Fin b → Bool) :=
  P.map (Equiv.arrowCongr (finCongr h) (Equiv.refl Bool))

lemma reindexDist_rfl {a : ℕ} (P : ProbDist (Fin a → Bool)) :
    reindexDist rfl P = P := by
  classical
  apply probDist_ext; intro x
  unfold reindexDist ProbDist.map; dsimp only
  rw [Finset.sum_eq_single x]
  · simp
  · intro x' _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma mutualInfo_channelJointDist_reindex {a b : ℕ} (h : a = b) (s₀ : Bool)
    (P : ProbDist (Fin a → Bool)) :
    mutualInfo (channelJointDist s₀ (reindexDist h P)) =
      mutualInfo (channelJointDist s₀ P) := by
  subst h; rw [reindexDist_rfl]

/-- Explicit concatenation of a list of independent binary input block distributions. -/
noncomputable def concatInputList :
    (ls : List (Σ k : ℕ, ProbDist (Fin k → Bool))) →
      ProbDist (Fin (ls.map Sigma.fst).sum → Bool)
  | [] => ProbDist.uniform
  | ⟨_, Q⟩ :: rest => concatDist Q (concatInputList rest)

lemma concatDist_pmf {n₁ n₂ : ℕ} (P₁ : ProbDist (Fin n₁ → Bool)) (P₂ : ProbDist (Fin n₂ → Bool))
    (x : Fin (n₁ + n₂) → Bool) :
    (concatDist P₁ P₂).pmf x =
      P₁.pmf (vecPrefix x (Nat.le_add_right n₁ n₂)) *
        P₂.pmf (vecSlice x n₁ (le_refl (n₁ + n₂))) := by
  classical
  unfold concatDist ProbDist.map ProbDist.prod; dsimp only
  let x₁ : Fin n₁ → Bool := vecPrefix x (Nat.le_add_right n₁ n₂)
  let x₂ : Fin n₂ → Bool := vecSlice x n₁ (le_refl (n₁ + n₂))
  have happ : vecAppend x₁ x₂ = x := by
    funext i; unfold vecAppend x₁ x₂ vecPrefix vecSlice
    by_cases h : i.1 < n₁
    · simp [h]
    · simp only [h, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
  rw [Finset.sum_eq_single (x₁, x₂)]
  · simp [happ]; rfl
  · intro p _ hne
    have hneq : vecAppend p.1 p.2 ≠ x := by
      intro heq; apply hne; apply Prod.ext
      · funext i; have := congrFun heq ⟨i.1, by omega⟩
        unfold vecAppend at this; simp [i.2] at this; exact this
      · funext i; have := congrFun heq ⟨n₁ + i.1, by omega⟩
        unfold vecAppend at this
        have hnot : ¬ (n₁ + i.1 < n₁) := by omega
        simp only [hnot, ↓reduceDIte] at this
        have hidx : (⟨n₁ + i.1 - n₁, by omega⟩ : Fin n₂) = i := Fin.ext (by dsimp only; omega)
        rw [hidx] at this; exact this
    simp [hneq]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma concatDist_nil_left {n : ℕ} (P : ProbDist (Fin n → Bool)) :
    concatDist (ProbDist.uniform : ProbDist (Fin 0 → Bool)) P =
      reindexDist (Nat.zero_add n).symm P := by
  classical
  apply probDist_ext; intro x
  rw [concatDist_pmf]
  have hu : (ProbDist.uniform : ProbDist (Fin 0 → Bool)).pmf (vecPrefix x (Nat.le_add_right 0 n)) = 1 := by
    unfold ProbDist.uniform; simp
  rw [hu, one_mul]
  unfold reindexDist ProbDist.map; dsimp only
  let x' : Fin n → Bool := fun i => x ⟨i.1, by omega⟩
  rw [Finset.sum_eq_single x']
  · have h1 : Equiv.arrowCongr (finCongr (Nat.zero_add n).symm) (Equiv.refl Bool) x' = x := by
      funext i; rfl
    rw [if_pos h1]
    congr 1; funext i; unfold vecSlice x'; congr 1; apply Fin.ext; dsimp only; omega
  · intro y _ hne
    have hneq : Equiv.arrowCongr (finCongr (Nat.zero_add n).symm) (Equiv.refl Bool) y ≠ x := by
      intro heq; apply hne; funext i
      have := congrFun heq ⟨i.1, by omega⟩; exact this
    simp [hneq]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma concatDist_nil_right {n : ℕ} (P : ProbDist (Fin n → Bool)) :
    concatDist P (ProbDist.uniform : ProbDist (Fin 0 → Bool)) = P := by
  apply probDist_ext; intro x
  rw [concatDist_pmf]
  have hu : (ProbDist.uniform : ProbDist (Fin 0 → Bool)).pmf (vecSlice x n (le_refl (n + 0))) = 1 := by
    unfold ProbDist.uniform; simp
  rw [hu, mul_one]; rfl

lemma concatDist_assoc {a b c : ℕ}
    (P₁ : ProbDist (Fin a → Bool)) (P₂ : ProbDist (Fin b → Bool)) (P₃ : ProbDist (Fin c → Bool)) :
    concatDist P₁ (concatDist P₂ P₃) =
      reindexDist (Nat.add_assoc a b c) (concatDist (concatDist P₁ P₂) P₃) := by
  classical
  apply probDist_ext; intro x
  rw [concatDist_pmf, concatDist_pmf]
  unfold reindexDist ProbDist.map; dsimp only
  let e := Equiv.arrowCongr (finCongr (Nat.add_assoc a b c)) (Equiv.refl Bool)
  rw [Finset.sum_eq_single (e.symm x)]
  · rw [if_pos (e.apply_symm_apply x), concatDist_pmf, concatDist_pmf, mul_assoc]
    have h1 : vecPrefix x (Nat.le_add_right a (b + c)) =
        vecPrefix (vecPrefix (e.symm x) (Nat.le_add_right (a + b) c)) (Nat.le_add_right a b) := by
      funext i; rfl
    have h2 : vecPrefix (vecSlice x a (le_refl (a + (b + c)))) (Nat.le_add_right b c) =
        vecSlice (vecPrefix (e.symm x) (Nat.le_add_right (a + b) c)) a (le_refl (a + b)) := by
      funext i; rfl
    have h3 : vecSlice (vecSlice x a (le_refl (a + (b + c)))) b (le_refl (b + c)) =
        vecSlice (e.symm x) (a + b) (le_refl (a + b + c)) := by
      funext i; unfold vecSlice e; dsimp only; congr 1; apply Fin.ext; simp [finCongr]; omega
    rw [h1, h2, h3]
  · intro y _ hne
    have hne' : Equiv.arrowCongr (finCongr (Nat.add_assoc a b c)) (Equiv.refl Bool) y ≠ x :=
      fun h => hne (by rw [← h]; exact (e.symm_apply_apply y).symm)
    rw [if_neg hne']
  · intro h; exact absurd (Finset.mem_univ _) h

lemma reindexDist_trans {a b c : ℕ} (h1 : a = b) (h2 : b = c) (P : ProbDist (Fin a → Bool)) :
    reindexDist h2 (reindexDist h1 P) = reindexDist (h1.trans h2) P := by
  subst h1; subst h2; simp [reindexDist_rfl]

lemma concatDist_reindex_right {a b c : ℕ} (h : b = c)
    (P₁ : ProbDist (Fin a → Bool)) (P₂ : ProbDist (Fin b → Bool)) :
    concatDist P₁ (reindexDist h P₂) =
      reindexDist (congrArg (a + ·) h) (concatDist P₁ P₂) := by
  subst h; simp [reindexDist_rfl]

lemma concatInputList_append (ls₁ ls₂ : List (Σ k : ℕ, ProbDist (Fin k → Bool))) :
    concatInputList (ls₁ ++ ls₂) =
      reindexDist (by simp : (ls₁.map Sigma.fst).sum + (ls₂.map Sigma.fst).sum =
          ((ls₁ ++ ls₂).map Sigma.fst).sum)
        (concatDist (concatInputList ls₁) (concatInputList ls₂)) := by
  induction ls₁ with
  | nil =>
    symm
    exact (congrArg (reindexDist (Nat.zero_add (ls₂.map Sigma.fst).sum))
        (concatDist_nil_left (concatInputList ls₂))).trans
      ((reindexDist_trans (Nat.zero_add _).symm (Nat.zero_add _) _).trans (reindexDist_rfl _))
  | cons hd rest ih =>
    rcases hd with ⟨k, Q⟩
    change concatDist Q (concatInputList (rest ++ ls₂)) = _
    rw [ih, concatDist_reindex_right, concatDist_assoc, reindexDist_trans]
    rfl

/-- Explicit multi-block joining bound for `concatInputList`. -/
theorem concatInputList_joining (s₀ : Bool)
    (ls : List (Σ k : ℕ, ProbDist (Bool × (Fin k → Bool)))) :
    mutualInfo (channelJointDist s₀ (concatInputList (ls.map fun p => (⟨p.1, p.2.snd⟩ : Σ k : ℕ, ProbDist (Fin k → Bool))))) ≥
      (ls.map fun p => F_block p.2 - 5).sum := by
  induction ls using List.reverseRecOn with
  | nil =>
    change 0 ≤ mutualInfo (channelJointDist s₀ (concatInputList []))
    exact InfoTheory.Bridge.mutualInfo_nonneg _
  | append_singleton init last ih =>
    have hmap : (init ++ [last]).map (fun p : Σ k, ProbDist (Bool × (Fin k → Bool)) =>
          (⟨p.1, p.2.snd⟩ : Σ k, ProbDist (Fin k → Bool))) =
        (init.map fun p => ⟨p.1, p.2.snd⟩) ++ [⟨last.1, last.2.snd⟩] := by simp
    rw [hmap, concatInputList_append, mutualInfo_channelJointDist_reindex]
    have hsingle : concatInputList [⟨last.1, last.2.snd⟩] = last.2.snd := by
      unfold concatInputList; exact concatDist_nil_right last.2.snd
    rw [hsingle]
    have htwo := lemma_joining_two_blocks s₀ (concatInputList (init.map fun p => ⟨p.1, p.2.snd⟩)) last.2
    simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    exact le_trans (add_le_add ih le_rfl) htwo

/-- Slice marginal of `concatDist P₁ P₂` on the left block is `P₁`. -/
lemma concatDist_map_left {n₁ n₂ : ℕ} (P₁ : ProbDist (Fin n₁ → Bool)) (P₂ : ProbDist (Fin n₂ → Bool)) :
    (concatDist P₁ P₂).map (fun x => vecPrefix x (Nat.le_add_right n₁ n₂)) = P₁ := by
  classical
  apply probDist_ext; intro x₁
  unfold ProbDist.map; dsimp only
  let e : ((Fin n₁ → Bool) × (Fin n₂ → Bool)) ≃ (Fin (n₁ + n₂) → Bool) :=
    { toFun := fun p => vecAppend p.1 p.2
      invFun := fun x => (vecPrefix x (Nat.le_add_right n₁ n₂), vecSlice x n₁ (le_refl (n₁ + n₂)))
      left_inv := fun ⟨a, b⟩ => Prod.ext
        (funext fun i => by change (if h : i.1 < n₁ then a ⟨i.1, h⟩ else b ⟨i.1 - n₁, by omega⟩) = a i; rw [dif_pos i.2])
        (funext fun i => by
          have hnot : ¬ (n₁ + i.1 < n₁) := by omega
          change (if h : n₁ + i.1 < n₁ then a ⟨n₁ + i.1, h⟩ else b ⟨n₁ + i.1 - n₁, by omega⟩) = b i
          rw [dif_neg hnot]; congr 1; apply Fin.ext; dsimp only; omega)
      right_inv := fun x => funext fun i => by
        by_cases h : i.1 < n₁
        · change (if h' : i.1 < n₁ then x ⟨i.1, by omega⟩ else _) = x i; rw [dif_pos h]
        · change (if h' : i.1 < n₁ then _ else x ⟨n₁ + (i.1 - n₁), by omega⟩) = x i
          rw [dif_neg h]; congr 1; apply Fin.ext; dsimp only; omega }
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
  have hpre : ∀ a b, vecPrefix (e (a, b)) (Nat.le_add_right n₁ n₂) = a := fun a b =>
    funext fun i => by change (if h : i.1 < n₁ then a ⟨i.1, h⟩ else b ⟨i.1 - n₁, by omega⟩) = a i; rw [dif_pos i.2]
  have hpmf : ∀ a b, (concatDist P₁ P₂).pmf (e (a, b)) = P₁.pmf a * P₂.pmf b := fun a b => by
    rw [concatDist_pmf, hpre]
    congr 1; congr 1; funext i
    have hnot : ¬ (n₁ + i.1 < n₁) := by omega
    change (if h : n₁ + i.1 < n₁ then a ⟨n₁ + i.1, h⟩ else b ⟨n₁ + i.1 - n₁, by omega⟩) = b i
    rw [dif_neg hnot]; congr 1; apply Fin.ext; dsimp only; omega
  simp_rw [hpre, hpmf]
  rw [Finset.sum_eq_single x₁]
  · simp [← Finset.mul_sum, P₂.sum_one]
  · intro a _ hne; apply Finset.sum_eq_zero; intro b _; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Slice marginal of `concatDist P₁ P₂` on the right block is `P₂`. -/
lemma concatDist_map_right {n₁ n₂ : ℕ} (P₁ : ProbDist (Fin n₁ → Bool)) (P₂ : ProbDist (Fin n₂ → Bool)) :
    (concatDist P₁ P₂).map (fun x => vecSlice x n₁ (le_refl (n₁ + n₂))) = P₂ := by
  classical
  apply probDist_ext; intro x₂
  unfold ProbDist.map; dsimp only
  let e : ((Fin n₁ → Bool) × (Fin n₂ → Bool)) ≃ (Fin (n₁ + n₂) → Bool) :=
    { toFun := fun p => vecAppend p.1 p.2
      invFun := fun x => (vecPrefix x (Nat.le_add_right n₁ n₂), vecSlice x n₁ (le_refl (n₁ + n₂)))
      left_inv := fun ⟨a, b⟩ => Prod.ext
        (funext fun i => by change (if h : i.1 < n₁ then a ⟨i.1, h⟩ else b ⟨i.1 - n₁, by omega⟩) = a i; rw [dif_pos i.2])
        (funext fun i => by
          have hnot : ¬ (n₁ + i.1 < n₁) := by omega
          change (if h : n₁ + i.1 < n₁ then a ⟨n₁ + i.1, h⟩ else b ⟨n₁ + i.1 - n₁, by omega⟩) = b i
          rw [dif_neg hnot]; congr 1; apply Fin.ext; dsimp only; omega)
      right_inv := fun x => funext fun i => by
        by_cases h : i.1 < n₁
        · change (if h' : i.1 < n₁ then x ⟨i.1, by omega⟩ else _) = x i; rw [dif_pos h]
        · change (if h' : i.1 < n₁ then _ else x ⟨n₁ + (i.1 - n₁), by omega⟩) = x i
          rw [dif_neg h]; congr 1; apply Fin.ext; dsimp only; omega }
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
  have hsli : ∀ a b, vecSlice (e (a, b)) n₁ (le_refl (n₁ + n₂)) = b := fun a b =>
    funext fun i => by
      have hnot : ¬ (n₁ + i.1 < n₁) := by omega
      change (if h : n₁ + i.1 < n₁ then a ⟨n₁ + i.1, h⟩ else b ⟨n₁ + i.1 - n₁, by omega⟩) = b i
      rw [dif_neg hnot]; congr 1; apply Fin.ext; dsimp only; omega
  have hpmf : ∀ a b, (concatDist P₁ P₂).pmf (e (a, b)) = P₁.pmf a * P₂.pmf b := fun a b => by
    rw [concatDist_pmf, hsli]
    congr 1; congr 1; funext i
    change (if h : i.1 < n₁ then a ⟨i.1, h⟩ else b ⟨i.1 - n₁, by omega⟩) = a i; rw [dif_pos i.2]
  simp_rw [hsli, hpmf]
  rw [Finset.sum_comm, Finset.sum_eq_single x₂]
  · simp [← Finset.sum_mul, P₁.sum_one]
  · intro b _ hne; apply Finset.sum_eq_zero; intro a _; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### 2. Trapdoor Lookback Mixing Lemma (`2^{-m}` TV Coupling) -/

/-- If `c` is not all-`true` on `Fin m`, then `stateAt s₁ x c (Fin.last m) = stateAt s₂ x c (Fin.last m)`. -/
lemma stateAt_last_eq_of_exists_false {m : ℕ} (s₁ s₂ : Bool) (x c : Fin m → Bool)
    (h : ∃ i : Fin m, c i = false) :
    stateAt s₁ x c (Fin.last m) = stateAt s₂ x c (Fin.last m) := by
  obtain ⟨i, hi⟩ := h
  have hge : ∀ j : Fin (m + 1), i.1 < j.1 → stateAt s₁ x c j = stateAt s₂ x c j := by
    intro j
    induction j using Fin.induction with
    | zero => intro h0; simp at h0
    | succ a iha =>
      intro ha
      rw [stateAt_succ, stateAt_succ]
      by_cases heq : a = i
      · subst heq; simp [hi, trapdoorStep]
      · have hlt : i.1 < a.1 := by
          have hne : a.1 ≠ i.1 := fun h => heq (Fin.ext h)
          simp [Fin.val_succ] at ha; omega
        rw [iha hlt]
  exact hge (Fin.last m) (by simp)

/-- Trapdoor output on a slice `[k, k + m)` equals `trapdoorOut (stateAt s₀ x c k) x_slice c_slice`. -/
lemma trapdoorOut_vecSlice {M k m : ℕ} (hk : k + m ≤ M) (s₀ : Bool) (x c : Fin M → Bool) :
    vecSlice (trapdoorOut s₀ x c) k hk =
      trapdoorOut (stateAt s₀ x c ⟨k, by omega⟩) (vecSlice x k hk) (vecSlice c k hk) := by
  have hst : ∀ j : Fin (m + 1),
      stateAt s₀ x c ⟨k + j.1, by omega⟩ =
        stateAt (stateAt s₀ x c ⟨k, by omega⟩) (vecSlice x k hk) (vecSlice c k hk) j := by
    intro j
    induction j using Fin.induction with
    | zero => simp [stateAt_zero]
    | succ a iha =>
      have hidx : (⟨k + a.succ.1, by omega⟩ : Fin (M + 1)) = (⟨k + a.1, by omega⟩ : Fin M).succ :=
        Fin.ext (by simp [Fin.val_succ]; omega)
      rw [hidx, stateAt_succ, stateAt_succ]
      have hcast : (⟨k + a.1, by omega⟩ : Fin M).castSucc = ⟨k + a.castSucc.1, by omega⟩ := rfl
      rw [hcast, iha]; rfl
  funext i
  unfold vecSlice trapdoorOut
  have h1 : (⟨k + i.1, by omega⟩ : Fin M).castSucc = ⟨k + i.castSucc.1, by omega⟩ := rfl
  rw [h1, hst i.castSucc]; rfl

/-- **Lookback mixing of the trapdoor channel:**
Suppose `P_X : ProbDist (Fin M → Bool)` has marginal `Q_mid : ProbDist (Fin (m + n) → Bool)` on
the slice `[k, k + m + n)`, and `ν : ProbDist (Bool × (Fin (m + n) → Bool))` has `ν.snd = Q_mid`.
Then the marginal of `(channelJointDist s₀ P_X).snd` on `[k + m, k + m + n)` is within `(1/2)^m`
pointwise of `(Q_nu ν).map (vecSlice · m le_rfl)`. -/
theorem trapdoor_lookback_mixing {M k m n : ℕ} (hk : k + (m + n) ≤ M)
    (s₀ : Bool) (P_X : ProbDist (Fin M → Bool))
    (ν : ProbDist (Bool × (Fin (m + n) → Bool)))
    (hmarg : P_X.map (fun x => vecSlice x k hk) = ν.snd) :
    ∀ y : Fin n → Bool,
      |((channelJointDist s₀ P_X).snd.map (fun yM => vecSlice yM (k + m) (by omega : k + m + n ≤ M))).pmf y -
        ((Q_nu ν).map (fun ymn => vecSlice ymn m (le_refl (m + n)))).pmf y| ≤ (1 / 2 : ℝ) ^ m := by
  classical
  intro y
  -- Split `Fin M` into `[0, k)`, `[k, k + m + n)`, `[k + m + n, M)` for coins `c`!
  -- Actually even simpler: for each `x : Fin M → Bool` and `c_mn : Fin (m + n) → Bool`,
  -- express both probabilities by integrating over `(x, c_pre, c_mn)` and `(b, x_mn, c_mn)`!
  have hLHS : ((channelJointDist s₀ P_X).snd.map (fun yM => vecSlice yM (k + m) (by omega : k + m + n ≤ M))).pmf y =
      ∑ x : Fin M → Bool, P_X.pmf x *
        ∑ c_pre : Fin k → Bool, (coinDist k).pmf c_pre *
          ∑ c_mn : Fin (m + n) → Bool, (coinDist (m + n)).pmf c_mn *
            (if vecSlice (trapdoorOut (stateAt s₀ (vecPrefix x (by omega)) c_pre (Fin.last k))
                (vecSlice x k hk) c_mn) m (le_refl (m + n)) = y then (1 : ℝ) else 0) := by
    -- Split `Fin M → Bool` coins into `(Fin k, Fin (m + n), Fin (M - (k + m + n)))`!
    let r := M - (k + (m + n))
    let eC : (Fin M → Bool) ≃ ((Fin k → Bool) × (Fin (m + n) → Bool) × (Fin r → Bool)) :=
      { toFun := fun c => (vecPrefix c (by omega), vecSlice c k hk, vecSlice c (k + (m + n)) (by omega))
        invFun := fun ⟨c1, c2, c3⟩ i =>
          if h1 : i.1 < k then c1 ⟨i.1, h1⟩
          else if h2 : i.1 < k + (m + n) then c2 ⟨i.1 - k, by omega⟩
          else c3 ⟨i.1 - (k + (m + n)), by omega⟩
        left_inv := fun c => funext fun i => by
          by_cases h1 : i.1 < k
          · simp [h1, vecPrefix]
          · by_cases h2 : i.1 < k + (m + n)
            · simp only [h1, h2, ↓reduceDIte, vecSlice]; congr 1; apply Fin.ext; dsimp only; omega
            · simp only [h1, h2, ↓reduceDIte, vecSlice]; congr 1; apply Fin.ext; dsimp only; omega
        right_inv := fun ⟨c1, c2, c3⟩ => by
          refine Prod.ext (funext fun i => by simp [vecPrefix, i.2]) (Prod.ext ?_ ?_)
          · funext i
            have h1 : ¬ (k + i.1 < k) := by omega
            have h2 : k + i.1 < k + (m + n) := by omega
            simp only [vecSlice, h1, h2, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
          · funext i
            have h1 : ¬ (k + (m + n) + i.1 < k) := by omega
            have h2 : ¬ (k + (m + n) + i.1 < k + (m + n)) := by omega
            simp only [vecSlice, h1, h2, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega }
    -- Unfold LHS
    have h1 : ((channelJointDist s₀ P_X).snd.map (fun yM => vecSlice yM (k + m) (by omega : k + m + n ≤ M))).pmf y =
        ∑ x : Fin M → Bool, P_X.pmf x *
          ∑ c : Fin M → Bool, (coinDist M).pmf c *
            (if vecSlice (trapdoorOut s₀ x c) (k + m) (by omega) = y then (1 : ℝ) else 0) := by
      unfold channelJointDist ProbDist.snd ProbDist.map ProbDist.prod; dsimp only
      -- Collapse the two `map`/`snd` sums
      trans (∑ xc : (Fin M → Bool) × (Fin M → Bool),
          if vecSlice (trapdoorOut s₀ xc.1 xc.2) (k + m) (by omega) = y then
            P_X.pmf xc.1 * (coinDist M).pmf xc.2
          else 0)
      · trans (∑ yM : Fin M → Bool, ∑ x' : Fin M → Bool, ∑ xc : (Fin M → Bool) × (Fin M → Bool),
            if vecSlice yM (k + m) (by omega) = y then
              if (xc.1, trapdoorOut s₀ xc.1 xc.2) = (x', yM) then
                P_X.pmf xc.1 * (coinDist M).pmf xc.2
              else 0
            else 0)
        · refine Finset.sum_congr rfl fun yM _ => ?_
          by_cases hy : vecSlice yM (k + m) (by omega) = y
          · simp only [hy, ↓reduceIte]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
          · simp [hy]
        · rw [Finset.sum_comm]
          conv_lhs => arg 2; ext x'; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun xc _ => ?_
          rw [Finset.sum_eq_single xc.1]
          · rw [Finset.sum_eq_single (trapdoorOut s₀ xc.1 xc.2)]
            · simp
            · intro yM _ hne; split_ifs with h2 h3
              · exact absurd (Prod.mk.inj h3).2 hne.symm
              · rfl
              · rfl
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro x' _ hne
            apply Finset.sum_eq_zero; intro yM _
            split_ifs with h2 h3
            · exact absurd (Prod.mk.inj h3).1 hne.symm
            · rfl
            · rfl
          · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
    rw [h1]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    rw [← Fintype.sum_equiv eC.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c1 _ => ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c2 _ => ?_
    have hslice_eq : ∀ c3 : Fin r → Bool,
        vecSlice (trapdoorOut s₀ x (eC.symm (c1, c2, c3))) (k + m) (by omega) =
          vecSlice (trapdoorOut (stateAt s₀ (vecPrefix x (by omega)) c1 (Fin.last k))
            (vecSlice x k hk) c2) m (le_refl (m + n)) := by
      intro c3
      have hst_k : stateAt s₀ x (eC.symm (c1, c2, c3)) ⟨k, by omega⟩ =
          stateAt s₀ (vecPrefix x (by omega)) c1 (Fin.last k) := by
        have hpre : ∀ j : Fin (k + 1),
            stateAt s₀ x (eC.symm (c1, c2, c3)) ⟨j.1, by omega⟩ =
              stateAt s₀ (vecPrefix x (by omega)) c1 j := by
          intro j; induction j using Fin.induction with
          | zero => rfl
          | succ a iha =>
            have hidx : (⟨a.succ.1, by omega⟩ : Fin (M + 1)) = (⟨a.1, by omega⟩ : Fin M).succ :=
              Fin.ext (by simp [Fin.val_succ])
            rw [hidx, stateAt_succ, stateAt_succ]
            have hcast : (⟨a.1, by omega⟩ : Fin M).castSucc = ⟨a.castSucc.1, by omega⟩ := rfl
            rw [hcast, iha]
            have hlt : a.1 < k := a.2
            simp [eC, hlt, vecPrefix]
        exact hpre (Fin.last k)
      have hc2 : vecSlice (eC.symm (c1, c2, c3)) k hk = c2 := by
        funext i; unfold vecSlice eC
        have h1 : ¬ (k + i.1 < k) := by omega
        have h2 : k + i.1 < k + (m + n) := by omega
        simp only [Equiv.coe_fn_symm_mk, h1, h2, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
      have htout := trapdoorOut_vecSlice hk s₀ x (eC.symm (c1, c2, c3))
      rw [hst_k, hc2] at htout
      funext i
      have := congrFun htout ⟨m + i.1, by omega⟩
      unfold vecSlice at this ⊢
      have hidx : (⟨k + (m + i.1), by omega⟩ : Fin M) = ⟨k + m + i.1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx] at this; exact this
    simp_rw [hslice_eq]
    have hcoin : ∀ c3 : Fin r → Bool,
        (coinDist M).pmf (eC.symm (c1, c2, c3)) =
          (coinDist k).pmf c1 * (coinDist (m + n)).pmf c2 * (coinDist r).pmf c3 := by
      intro c3; simp only [coinDist_pmf, ← pow_add]
      congr 1; omega
    simp_rw [hcoin]
    have hsum3 : (∑ c3 : Fin r → Bool,
        (coinDist k).pmf c1 * (coinDist (m + n)).pmf c2 * (coinDist r).pmf c3 *
          (if vecSlice (trapdoorOut (stateAt s₀ (vecPrefix x (by omega)) c1 (Fin.last k))
            (vecSlice x k hk) c2) m (le_refl (m + n)) = y then (1 : ℝ) else 0)) =
        (coinDist k).pmf c1 * ((coinDist (m + n)).pmf c2 *
          (if vecSlice (trapdoorOut (stateAt s₀ (vecPrefix x (by omega)) c1 (Fin.last k))
            (vecSlice x k hk) c2) m (le_refl (m + n)) = y then (1 : ℝ) else 0)) := by
      have hfac : ∀ c3 : Fin r → Bool,
          (coinDist k).pmf c1 * (coinDist (m + n)).pmf c2 * (coinDist r).pmf c3 *
            (if vecSlice (trapdoorOut (stateAt s₀ (vecPrefix x (by omega)) c1 (Fin.last k))
              (vecSlice x k hk) c2) m (le_refl (m + n)) = y then (1 : ℝ) else 0) =
          (coinDist r).pmf c3 * ((coinDist k).pmf c1 * ((coinDist (m + n)).pmf c2 *
            (if vecSlice (trapdoorOut (stateAt s₀ (vecPrefix x (by omega)) c1 (Fin.last k))
              (vecSlice x k hk) c2) m (le_refl (m + n)) = y then (1 : ℝ) else 0))) := fun _ => by ring
      simp_rw [hfac, ← Finset.sum_mul, (coinDist r).sum_one, one_mul]
    exact hsum3
  -- Express RHS using `(x, c_pre)` and `(b, c_mn)` via `hmarg`:
  have hRHS : ((Q_nu ν).map (fun ymn => vecSlice ymn m (le_refl (m + n)))).pmf y =
      ∑ b : Bool, ∑ xmn : Fin (m + n) → Bool, ν.pmf (b, xmn) *
        ∑ c_mn : Fin (m + n) → Bool, (coinDist (m + n)).pmf c_mn *
          (if vecSlice (trapdoorOut b xmn c_mn) m (le_refl (m + n)) = y then (1 : ℝ) else 0) := by
    unfold Q_nu channelJointDistB ProbDist.snd ProbDist.map ProbDist.prod; dsimp only
    trans (∑ z : (Bool × (Fin (m + n) → Bool)) × (Fin (m + n) → Bool),
        if vecSlice (trapdoorOut z.1.1 z.1.2 z.2) m (le_refl (m + n)) = y then
          ν.pmf z.1 * (coinDist (m + n)).pmf z.2
        else 0)
    · trans (∑ ymn : Fin (m + n) → Bool, ∑ bx : Bool × (Fin (m + n) → Bool),
          ∑ z : (Bool × (Fin (m + n) → Bool)) × (Fin (m + n) → Bool),
            if vecSlice ymn m (le_refl (m + n)) = y then
              if (z.1, trapdoorOut z.1.1 z.1.2 z.2) = (bx, ymn) then
                ν.pmf z.1 * (coinDist (m + n)).pmf z.2
              else 0
            else 0)
      · refine Finset.sum_congr rfl fun ymn _ => ?_
        by_cases hy : vecSlice ymn m (le_refl (m + n)) = y
        · simp only [hy, ↓reduceIte]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
        · simp [hy]
      · rw [Finset.sum_comm]
        conv_lhs => arg 2; ext bx; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_eq_single z.1]
        · rw [Finset.sum_eq_single (trapdoorOut z.1.1 z.1.2 z.2)]
          · simp
          · intro ymn _ hne; split_ifs with h2 h3
            · exact absurd (Prod.mk.inj h3).2 hne.symm
            · rfl
            · rfl
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro bx _ hne
          apply Finset.sum_eq_zero; intro ymn _
          split_ifs with h2 h3
          · exact absurd (Prod.mk.inj h3).1 hne.symm
          · rfl
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun xmn _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
  -- Now compare `hLHS` and `hRHS` by splitting `c_mn` into `c_m = vecPrefix c_mn (Nat.le_add_right m n)`!
  -- Whenever `c_m ≠ fun _ => true`, `vecSlice (trapdoorOut s xmn c_mn) m le_rfl` is INDEPENDENT of `s : Bool`!
  have hindep : ∀ (s₁ s₂ : Bool) (xmn c_mn : Fin (m + n) → Bool),
      (∃ i : Fin m, c_mn ⟨i.1, by omega⟩ = false) →
      vecSlice (trapdoorOut s₁ xmn c_mn) m (le_refl (m + n)) =
        vecSlice (trapdoorOut s₂ xmn c_mn) m (le_refl (m + n)) := by
    intro s₁ s₂ xmn c_mn ⟨i, hi⟩
    rw [trapdoorOut_vecSlice (le_refl (m + n)) s₁, trapdoorOut_vecSlice (le_refl (m + n)) s₂]
    have hst : stateAt s₁ xmn c_mn ⟨m, by omega⟩ = stateAt s₂ xmn c_mn ⟨m, by omega⟩ := by
      have hpre : ∀ (s : Bool) (j : Fin (m + 1)),
          stateAt s xmn c_mn ⟨j.1, by omega⟩ =
            stateAt s (vecPrefix xmn (Nat.le_add_right m n)) (vecPrefix c_mn (Nat.le_add_right m n)) j := by
        intro s j; induction j using Fin.induction with
        | zero => rfl
        | succ a iha =>
          have hidx : (⟨a.succ.1, by omega⟩ : Fin (m + n + 1)) = (⟨a.1, by omega⟩ : Fin (m + n)).succ :=
            Fin.ext (by simp [Fin.val_succ])
          rw [hidx, stateAt_succ, stateAt_succ]
          have hcast : (⟨a.1, by omega⟩ : Fin (m + n)).castSucc = ⟨a.castSucc.1, by omega⟩ := rfl
          rw [hcast, iha]; rfl
      have hml : (⟨m, by omega⟩ : Fin (m + n + 1)) = ⟨(Fin.last m).1, by omega⟩ := rfl
      rw [hml, hpre s₁ (Fin.last m), hpre s₂ (Fin.last m)]
      exact stateAt_last_eq_of_exists_false s₁ s₂ _ _ ⟨i, hi⟩
    rw [hst]
  -- Define `good c_mn := ∃ i : Fin m, c_mn ⟨i.1, by omega⟩ = false`.
  -- On `good c_mn`, both `hLHS` and `hRHS` integrate the SAME function of `(xmn, c_mn)` against `ν.snd`!
  let good : (Fin (m + n) → Bool) → Prop := fun c_mn => ∃ i : Fin m, c_mn ⟨i.1, by omega⟩ = false
  have hLHS_good :
      (∑ x : Fin M → Bool, P_X.pmf x *
        ∑ c_pre : Fin k → Bool, (coinDist k).pmf c_pre *
          ∑ c_mn : Fin (m + n) → Bool, (coinDist (m + n)).pmf c_mn *
            (if good c_mn then
              if vecSlice (trapdoorOut (stateAt s₀ (vecPrefix x (by omega)) c_pre (Fin.last k))
                (vecSlice x k hk) c_mn) m (le_refl (m + n)) = y then (1 : ℝ) else 0
            else 0)) =
      ∑ xmn : Fin (m + n) → Bool, ν.snd.pmf xmn *
        ∑ c_mn : Fin (m + n) → Bool, (coinDist (m + n)).pmf c_mn *
          (if good c_mn then
            if vecSlice (trapdoorOut false xmn c_mn) m (le_refl (m + n)) = y then (1 : ℝ) else 0
          else 0) := by
    have hstep1 : ∀ (x : Fin M → Bool) (c_pre : Fin k → Bool) (c_mn : Fin (m + n) → Bool),
        (if good c_mn then
          if vecSlice (trapdoorOut (stateAt s₀ (vecPrefix x (by omega)) c_pre (Fin.last k))
            (vecSlice x k hk) c_mn) m (le_refl (m + n)) = y then (1 : ℝ) else 0
        else 0) =
        (if good c_mn then
          if vecSlice (trapdoorOut false (vecSlice x k hk) c_mn) m (le_refl (m + n)) = y then (1 : ℝ) else 0
        else 0) := by
      intro x c_pre c_mn
      by_cases hg : good c_mn
      · simp only [hg, ↓reduceIte, hindep _ false _ _ hg]
      · simp [hg]
    simp_rw [hstep1, ← Finset.sum_mul, (coinDist k).sum_one, one_mul]
    symm
    rw [← hmarg]
    unfold ProbDist.map; dsimp only
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (vecSlice x k hk)]
    · simp
    · intro xmn _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hRHS_good :
      (∑ b : Bool, ∑ xmn : Fin (m + n) → Bool, ν.pmf (b, xmn) *
        ∑ c_mn : Fin (m + n) → Bool, (coinDist (m + n)).pmf c_mn *
          (if good c_mn then
            if vecSlice (trapdoorOut b xmn c_mn) m (le_refl (m + n)) = y then (1 : ℝ) else 0
          else 0)) =
      ∑ xmn : Fin (m + n) → Bool, ν.snd.pmf xmn *
        ∑ c_mn : Fin (m + n) → Bool, (coinDist (m + n)).pmf c_mn *
          (if good c_mn then
            if vecSlice (trapdoorOut false xmn c_mn) m (le_refl (m + n)) = y then (1 : ℝ) else 0
          else 0) := by
    have hstep1 : ∀ (b : Bool) (xmn c_mn : Fin (m + n) → Bool),
        (if good c_mn then
          if vecSlice (trapdoorOut b xmn c_mn) m (le_refl (m + n)) = y then (1 : ℝ) else 0
        else 0) =
        (if good c_mn then
          if vecSlice (trapdoorOut false xmn c_mn) m (le_refl (m + n)) = y then (1 : ℝ) else 0
        else 0) := by
      intro b xmn c_mn
      by_cases hg : good c_mn
      · simp only [hg, ↓reduceIte, hindep b false _ _ hg]
      · simp [hg]
    simp_rw [hstep1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun xmn _ => ?_
    rw [← Finset.sum_mul]; rfl
  -- Probability of `¬ good c_mn` under `coinDist (m + n)` is `(1 / 2) ^ m`!
  have hbad_prob : (∑ c_mn : Fin (m + n) → Bool, (coinDist (m + n)).pmf c_mn *
      (if good c_mn then (0 : ℝ) else 1)) = (1 / 2 : ℝ) ^ m := by
    let eS : (Fin (m + n) → Bool) ≃ ((Fin m → Bool) × (Fin n → Bool)) :=
      { toFun := fun c => (vecPrefix c (Nat.le_add_right m n), vecSlice c m (le_refl (m + n)))
        invFun := fun p => vecAppend p.1 p.2
        left_inv := fun c => funext fun i => by
          unfold vecAppend vecPrefix vecSlice; by_cases h : i.1 < m
          · simp [h]
          · simp only [h, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
        right_inv := fun ⟨a, b⟩ => Prod.ext
          (funext fun i => by unfold vecPrefix vecAppend; simp [i.2])
          (funext fun i => by
            unfold vecSlice vecAppend; have hnot : ¬ (m + i.1 < m) := by omega
            simp only [hnot, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega) }
    rw [← Fintype.sum_equiv eS.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (fun _ : Fin m => true)]
    · have hnotg : ∀ c2 : Fin n → Bool, ¬ good (eS.symm (fun _ => true, c2)) := by
        intro c2 ⟨i, hi⟩
        unfold eS vecAppend at hi; simp [i.2] at hi
      simp only [hnotg, ↓reduceIte, mul_one, coinDist_pmf, pow_add, ← Finset.mul_sum]
      have hcard : (∑ _ : Fin n → Bool, (1 / 2 : ℝ) ^ n) = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast; rw [← mul_pow]; norm_num
      rw [hcard, mul_one]
    · intro c1 _ hne
      apply Finset.sum_eq_zero; intro c2 _
      have hg : good (eS.symm (c1, c2)) := by
        by_contra hng
        apply hne; funext i
        cases hc : c1 i
        · exfalso; apply hng; refine ⟨i, ?_⟩; unfold eS vecAppend; simp [i.2, hc]
        · rfl
      simp [hg]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Both `hLHS - hLHS_good` and `hRHS - hRHS_good` lie in `[0, (1/2)^m]`!
  have hLHS_diff : 0 ≤ ((channelJointDist s₀ P_X).snd.map (fun yM => vecSlice yM (k + m) (by omega : k + m + n ≤ M))).pmf y -
      (∑ xmn : Fin (m + n) → Bool, ν.snd.pmf xmn *
        ∑ c_mn : Fin (m + n) → Bool, (coinDist (m + n)).pmf c_mn *
          (if good c_mn then
            if vecSlice (trapdoorOut false xmn c_mn) m (le_refl (m + n)) = y then (1 : ℝ) else 0
          else 0)) ∧
      ((channelJointDist s₀ P_X).snd.map (fun yM => vecSlice yM (k + m) (by omega : k + m + n ≤ M))).pmf y -
      (∑ xmn : Fin (m + n) → Bool, ν.snd.pmf xmn *
        ∑ c_mn : Fin (m + n) → Bool, (coinDist (m + n)).pmf c_mn *
          (if good c_mn then
            if vecSlice (trapdoorOut false xmn c_mn) m (le_refl (m + n)) = y then (1 : ℝ) else 0
          else 0)) ≤ (1 / 2 : ℝ) ^ m := by
    rw [hLHS, ← hLHS_good, ← Finset.sum_sub_distrib]
    have hrew : ∀ x : Fin M → Bool,
        P_X.pmf x * (∑ c_pre : Fin k → Bool, (coinDist k).pmf c_pre *
          ∑ c_mn : Fin (m + n) → Bool, (coinDist (m + n)).pmf c_mn *
            (if vecSlice (trapdoorOut (stateAt s₀ (vecPrefix x (by omega)) c_pre (Fin.last k))
              (vecSlice x k hk) c_mn) m (le_refl (m + n)) = y then (1 : ℝ) else 0)) -
        P_X.pmf x * (∑ c_pre : Fin k → Bool, (coinDist k).pmf c_pre *
          ∑ c_mn : Fin (m + n) → Bool, (coinDist (m + n)).pmf c_mn *
            (if good c_mn then
              if vecSlice (trapdoorOut (stateAt s₀ (vecPrefix x (by omega)) c_pre (Fin.last k))
                (vecSlice x k hk) c_mn) m (le_refl (m + n)) = y then (1 : ℝ) else 0
            else 0)) =
        P_X.pmf x * (∑ c_pre : Fin k → Bool, (coinDist k).pmf c_pre *
          ∑ c_mn : Fin (m + n) → Bool, (coinDist (m + n)).pmf c_mn *
            (if good c_mn then 0
            else if vecSlice (trapdoorOut (stateAt s₀ (vecPrefix x (by omega)) c_pre (Fin.last k))
              (vecSlice x k hk) c_mn) m (le_refl (m + n)) = y then (1 : ℝ) else 0)) := by
      intro x; rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun c_pre _ => ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun c_mn _ => ?_
      rw [← mul_sub]; congr 1; by_cases hg : good c_mn <;> simp [hg]
    simp_rw [hrew]
    constructor
    · refine Finset.sum_nonneg fun x _ => mul_nonneg (P_X.nonneg x) <|
        Finset.sum_nonneg fun c_pre _ => mul_nonneg ((coinDist k).nonneg c_pre) <|
          Finset.sum_nonneg fun c_mn _ => mul_nonneg ((coinDist (m + n)).nonneg c_mn) (by split_ifs <;> norm_num)
    · calc _ ≤ ∑ x : Fin M → Bool, P_X.pmf x *
              ∑ c_pre : Fin k → Bool, (coinDist k).pmf c_pre *
                ∑ c_mn : Fin (m + n) → Bool, (coinDist (m + n)).pmf c_mn * (if good c_mn then (0 : ℝ) else 1) := by
            refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c_pre _ =>
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c_mn _ =>
                mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) ((coinDist (m + n)).nonneg c_mn))
              ((coinDist k).nonneg c_pre)) (P_X.nonneg x)
        _ = (1 / 2 : ℝ) ^ m := by
            simp_rw [hbad_prob, ← Finset.sum_mul, (coinDist k).sum_one, one_mul, P_X.sum_one, one_mul]
  have hRHS_diff : 0 ≤ ((Q_nu ν).map (fun ymn => vecSlice ymn m (le_refl (m + n)))).pmf y -
      (∑ xmn : Fin (m + n) → Bool, ν.snd.pmf xmn *
        ∑ c_mn : Fin (m + n) → Bool, (coinDist (m + n)).pmf c_mn *
          (if good c_mn then
            if vecSlice (trapdoorOut false xmn c_mn) m (le_refl (m + n)) = y then (1 : ℝ) else 0
          else 0)) ∧
      ((Q_nu ν).map (fun ymn => vecSlice ymn m (le_refl (m + n)))).pmf y -
      (∑ xmn : Fin (m + n) → Bool, ν.snd.pmf xmn *
        ∑ c_mn : Fin (m + n) → Bool, (coinDist (m + n)).pmf c_mn *
          (if good c_mn then
            if vecSlice (trapdoorOut false xmn c_mn) m (le_refl (m + n)) = y then (1 : ℝ) else 0
          else 0)) ≤ (1 / 2 : ℝ) ^ m := by
    rw [hRHS, ← hRHS_good, ← Finset.sum_sub_distrib]
    have hrew : ∀ b : Bool,
        (∑ xmn : Fin (m + n) → Bool, ν.pmf (b, xmn) *
          ∑ c_mn : Fin (m + n) → Bool, (coinDist (m + n)).pmf c_mn *
            (if vecSlice (trapdoorOut b xmn c_mn) m (le_refl (m + n)) = y then (1 : ℝ) else 0)) -
        (∑ xmn : Fin (m + n) → Bool, ν.pmf (b, xmn) *
          ∑ c_mn : Fin (m + n) → Bool, (coinDist (m + n)).pmf c_mn *
            (if good c_mn then
              if vecSlice (trapdoorOut b xmn c_mn) m (le_refl (m + n)) = y then (1 : ℝ) else 0
            else 0)) =
        ∑ xmn : Fin (m + n) → Bool, ν.pmf (b, xmn) *
          ∑ c_mn : Fin (m + n) → Bool, (coinDist (m + n)).pmf c_mn *
            (if good c_mn then 0
            else if vecSlice (trapdoorOut b xmn c_mn) m (le_refl (m + n)) = y then (1 : ℝ) else 0) := by
      intro b; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun xmn _ => ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun c_mn _ => ?_
      rw [← mul_sub]; congr 1; by_cases hg : good c_mn <;> simp [hg]
    simp_rw [hrew]
    constructor
    · refine Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun xmn _ => mul_nonneg (ν.nonneg (b, xmn)) <|
        Finset.sum_nonneg fun c_mn _ => mul_nonneg ((coinDist (m + n)).nonneg c_mn) (by split_ifs <;> norm_num)
    · calc _ ≤ ∑ b : Bool, ∑ xmn : Fin (m + n) → Bool, ν.pmf (b, xmn) *
              ∑ c_mn : Fin (m + n) → Bool, (coinDist (m + n)).pmf c_mn * (if good c_mn then (0 : ℝ) else 1) := by
            refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun xmn _ =>
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c_mn _ =>
                mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) ((coinDist (m + n)).nonneg c_mn))
              (ν.nonneg (b, xmn))
        _ = (1 / 2 : ℝ) ^ m := by
            simp_rw [hbad_prob, ← Finset.sum_mul]
            rw [← Fintype.sum_prod_type, ν.sum_one, one_mul]
  rw [abs_le]
  constructor <;> linarith

end InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket
