import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.DivBound

/-!
# Sparse Flag Divergence Bound and Full Support (Theorem 1(c), Parts 1–2)

This module proves:
- `thm_div_bound`: for any stationary capacity-achieving `P : StationaryJointProcess`,
  `n ≥ 1`, and test law `νPi : ProbDist (Bool × (Fin n → Bool))`, letting
  `V_Π := Q_nu ((P.nu 0).fst.prod νPi.snd)`, we have `AbsCont V_Π (P.outDist n)` and
  `klDivergence V_Π (P.outDist n) ≤ n * C_TD - F_block νPi + 10`.
- `thm_convergence_c_full_support`: for every stationary capacity-achieving `P`, `n ≥ 1`,
  and `y : Fin n → Bool`, `0 < (P.outDist n).pmf y`.
-/

open scoped BigOperators
open InfoTheory

namespace InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket

/-! ### 1. Stationarity Helpers for `StationaryJointProcess` -/

private lemma map_comp_eq_cd {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β) (g : β → γ) (P : ProbDist α) :
    (P.map f).map g = P.map (g ∘ f) := by
  classical
  apply probDist_ext; intro c
  unfold ProbDist.map; dsimp only
  trans (∑ b : β, ∑ a : α, if g b = c then if f a = b then P.pmf a else 0 else 0)
  · refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : g b = c
    · simp only [h, ↓reduceIte]
    · simp [h]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (f a)]
    · simp only [↓reduceIte, Function.comp_apply]
    · intro b _ hne; split_ifs with h1 h2
      · exact absurd h2.symm hne
      · rfl
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h

/-- If `P` achieves `C_TD`, then `F_block (P.nu k) ≥ k * C_TD` for all `k ≥ 1`. -/
lemma StationaryJointProcess.F_block_ge_of_opt (P : StationaryJointProcess)
    (hopt : P.statRate = C_TD) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * C_TD ≤ F_block (P.nu k) := by
  unfold F_block
  have hH : (k : ℝ) * P.outEntropyRate ≤ shannonEntropy (P.outDist k) := by
    have hk_eq : k = (k - 1) + 1 := by omega
    rw [hk_eq]
    have hinf : P.outEntropyRate ≤ shannonEntropy (P.outDist ((k - 1) + 1)) / (((k - 1) + 1 : ℕ) : ℝ) := by
      unfold StationaryJointProcess.outEntropyRate
      exact ciInf_le ⟨0, fun _ ⟨m, hm⟩ => by
        rw [← hm]; exact div_nonneg (InfoTheory.Bridge.shannonEntropy_nonneg _) (by positivity)⟩ (k - 1)
    have hpos : (0 : ℝ) < (((k - 1) + 1 : ℕ) : ℝ) := by positivity
    have hmul := (le_div_iff₀ hpos).mp hinf
    linarith
  have hd : d_nu (P.nu k) = (k : ℝ) * P.mismatchRate := by
    by_cases hk2 : 2 ≤ k
    · rw [flow_balance_d_nu hk2 (P.nu k) (P.flowBalanced k hk2)]
      congr 1
      -- `Pr_{P.nu k}(B ≠ X_0) = Pr_{P.nu 1}(B ≠ X_0)` by `P.consistent_le`
      have hc := P.consistent_le (show 1 ≤ k by omega)
      unfold StationaryJointProcess.mismatchRate
      rw [← hc]
      classical
      unfold ProbDist.map; dsimp only
      trans (∑ bx : Bool × (Fin k → Bool), ∑ bx1 : Bool × (Fin 1 → Bool),
          if bx1.1 ≠ bx1.2 0 then if (bx.1, vecPrefix bx.2 (by omega)) = bx1 then (P.nu k).pmf bx else 0 else 0)
      · refine Finset.sum_congr rfl fun bx _ => ?_
        rw [Finset.sum_eq_single (bx.1, vecPrefix bx.2 (by omega))]
        · have h0 : vecPrefix bx.2 (show 1 ≤ k by omega) 0 = bx.2 ⟨0, by omega⟩ := rfl
          simp only [↓reduceIte, h0]
        · intro bx1 _ hne; split_ifs with h1 h2
          · exact absurd h2.symm hne
          · rfl
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun bx1 _ => ?_
        by_cases h : bx1.1 ≠ bx1.2 0
        · rw [if_pos h]
          refine Finset.sum_congr rfl fun _ _ => ?_
          rw [if_pos h]
          split_ifs <;> rfl
        · rw [if_neg h]; simp [h]
    · have hk1 : k = 1 := by omega
      subst hk1
      unfold d_nu StationaryJointProcess.mismatchRate
      simp only [Nat.cast_one, one_mul, Fin.sum_univ_one]
      refine Finset.sum_congr rfl fun bx _ => ?_
      have h0 : (0 : Fin 1).castSucc = 0 := rfl
      rw [h0, belief_zero]
      cases bx.1 <;> cases bx.2 0 <;> simp [boolToReal]
  unfold StationaryJointProcess.statRate at hopt
  unfold StationaryJointProcess.outDist at hH
  rw [hd, ← hopt]; linarith

/-- One-step shift invariance of the input marginal `(P.nu (k + 1)).snd`. -/
lemma StationaryJointProcess.nu_snd_tail (P : StationaryJointProcess) (k : ℕ) :
    (P.nu (k + 1)).snd.map vecTail = (P.nu k).snd := by
  classical
  by_cases hk : k = 0
  · subst hk
    apply probDist_ext; intro x
    have h1 := ((P.nu 1).snd.map vecTail).sum_one
    have h2 := (P.nu 0).snd.sum_one
    have huniq : ∀ y : Fin 0 → Bool, y = x := fun y => funext fun i => i.elim0
    rw [Finset.sum_eq_single x] at h1 h2
    · linarith
    · intro y _ hne; exact absurd (huniq y) hne
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro y _ hne; exact absurd (huniq y) hne
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hfb := P.flowBalanced (k + 1) (by omega)
    have hcons := P.consistent k
    apply probDist_ext; intro x
    -- `∑ s, flowOut (P.nu (k+1)) (s, x) = ∑ s, flowIn (P.nu (k+1)) (s, x)`
    have hsum : ∑ s : Bool, flowOut (by omega : 1 ≤ k + 1) (P.nu (k + 1)) (s, x) =
        ∑ s : Bool, flowIn (P.nu (k + 1)) (s, x) :=
      Finset.sum_congr rfl fun s _ => hfb (s, x)
    have hL : (∑ s : Bool, flowOut (by omega : 1 ≤ k + 1) (P.nu (k + 1)) (s, x)) =
        ((P.nu (k + 1)).snd.map vecTail).pmf x := by
      unfold flowOut ProbDist.map ProbDist.snd; dsimp only
      rw [Finset.sum_comm, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun x' _ => ?_
      by_cases hx : vecTail x' = x
      · simp only [hx, ↓reduceIte]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Fintype.sum_bool]
        cases b <;> cases x' ⟨0, by omega⟩ <;> simp <;> ring
      · simp [hx]
    have hR : (∑ s : Bool, flowIn (P.nu (k + 1)) (s, x)) = (P.nu k).snd.pmf x := by
      rw [← hcons]
      unfold flowIn ProbDist.snd ProbDist.map; dsimp only
      refine Finset.sum_congr rfl fun s _ => ?_
      refine Finset.sum_congr rfl fun bx _ => ?_
      have heq : (bx.1 = s ∧ vecInit bx.2 = x) ↔ (bx.1, vecPrefix bx.2 (Nat.le_succ k)) = (s, x) := by
        have hvp : vecInit bx.2 = vecPrefix bx.2 (Nat.le_succ k) := funext fun i => rfl
        rw [hvp, Prod.ext_iff]
      by_cases h : bx.1 = s ∧ vecInit bx.2 = x
      · rw [if_pos h, if_pos (heq.mp h)]
      · rw [if_neg h, if_neg (mt heq.mpr h)]
    linarith

/-- Contiguous slice marginal of `(P.nu L).snd` is `(P.nu m).snd`. -/
lemma StationaryJointProcess.nu_snd_slice (P : StationaryJointProcess) {L k m : ℕ} (hk : k + m ≤ L) :
    (P.nu L).snd.map (fun x => vecSlice x k hk) = (P.nu m).snd := by
  induction k generalizing L with
  | zero =>
    have hle : m ≤ L := by omega
    have hcons := P.consistent_le hle
    classical
    apply probDist_ext; intro x
    rw [← hcons]
    unfold ProbDist.map ProbDist.snd; dsimp only
    rw [Finset.sum_comm, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun xL _ => ?_
    have heq : vecSlice xL 0 hk = vecPrefix xL hle := by
      funext i; unfold vecSlice vecPrefix; congr 1; apply Fin.ext; dsimp only; omega
    by_cases h : vecSlice xL 0 hk = x
    · simp only [h, ↓reduceIte]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single b]
      · simp [← heq, h]
      · intro b' _ hne; simp [Ne.symm hne]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · simp only [h, ↓reduceIte]
      symm
      apply Finset.sum_eq_zero; intro b _
      apply Finset.sum_eq_zero; intro b' _
      have : (b, vecPrefix xL hle) ≠ (b', x) := fun he => h (by rw [heq]; exact (Prod.mk.inj he).2)
      simp [this]
  | succ k ih =>
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    have hk' : k + m ≤ L' := by omega
    have hcomp : (fun x : Fin (L' + 1) → Bool => vecSlice x (k + 1) hk) =
        (fun x' : Fin L' → Bool => vecSlice x' k hk') ∘ vecTail := by
      funext x i; unfold vecSlice vecTail; congr 1; apply Fin.ext; dsimp only; omega
    rw [hcomp, ← map_comp_eq_cd, P.nu_snd_tail L']
    exact ih hk'

/-- Output slice stationarity: `(P.outDist (m + n)).map (vecSlice · m le_rfl) = P.outDist n`. -/
lemma StationaryJointProcess.outDist_slice (P : StationaryJointProcess) (m n : ℕ) :
    (P.outDist (m + n)).map (fun y => vecSlice y m (le_refl (m + n))) = P.outDist n := by
  induction m with
  | zero =>
    classical
    apply probDist_ext; intro y
    unfold ProbDist.map; dsimp only
    let e : (Fin (0 + n) → Bool) ≃ (Fin n → Bool) :=
      Equiv.arrowCongr (finCongr (Nat.zero_add n)) (Equiv.refl Bool)
    have hzero : P.outDist (0 + n) = (P.outDist n).map e.symm := by
      have h1 : ∀ {a b : ℕ} (hab : a = b),
          P.outDist a = (P.outDist b).map (Equiv.arrowCongr (finCongr hab.symm) (Equiv.refl Bool)) := by
        intro a b hab; subst hab
        apply probDist_ext; intro z; unfold ProbDist.map; dsimp only
        rw [Finset.sum_eq_single z]
        · simp
        · intro z' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      exact h1 (Nat.zero_add n)
    rw [hzero]
    unfold ProbDist.map; dsimp only
    trans (∑ z : Fin n → Bool, if z = y then (P.outDist n).pmf z else 0)
    · trans (∑ y0 : Fin (0 + n) → Bool, ∑ z : Fin n → Bool,
          if vecSlice y0 0 (le_refl (0 + n)) = y then if e.symm z = y0 then (P.outDist n).pmf z else 0 else 0)
      · refine Finset.sum_congr rfl fun y0 _ => ?_
        by_cases hy : vecSlice y0 0 (le_refl (0 + n)) = y
        · simp only [hy, ↓reduceIte]
          exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
        · simp [hy]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_eq_single (e.symm z)]
        · have hs : vecSlice (e.symm z) 0 (le_refl (0 + n)) = z := by
            funext i; unfold vecSlice e; simp [Equiv.arrowCongr, finCongr]
          simp [hs]
        · intro y0 _ hne; split_ifs with h1 h2
          · exact absurd h2.symm hne
          · rfl
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single y]
      · simp
      · intro z _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  | succ m ih =>
    by_cases hmn : m + n = 0
    · have hm0 : m = 0 := by omega
      have hn0 : n = 0 := by omega
      subst hm0; subst hn0
      apply probDist_ext; intro y
      have h1 := ((P.outDist 1).map (fun y' => vecSlice y' 1 (by omega : 1 + 0 ≤ 1))).sum_one
      have h2 := (P.outDist 0).sum_one
      have huniq : ∀ z : Fin 0 → Bool, z = y := fun z => funext fun i => i.elim0
      rw [Finset.sum_eq_single y] at h1 h2
      · linarith
      · intro z _ hne; exact absurd (huniq z) hne
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro z _ hne; exact absurd (huniq z) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hge2 : 2 ≤ m + 1 + n := by omega
      have hshift := flow_balance_out_shift hge2 (P.nu (m + 1 + n)) (P.flowBalanced _ hge2)
      -- `P.outDist (m + 1 + n)` mapped by `vecTail` equals `P.outDist (m + 1 + n)` mapped by `vecInit` = `P.outDist (m + n)`!
      have hinit : (P.outDist (m + 1 + n)).map vecInit =
          (P.outDist (m + n)).map (Equiv.arrowCongr (finCongr (by omega : m + n = m + 1 + n - 1)) (Equiv.refl Bool)) := by
        have hcons := P.consistent_le (show m + n ≤ m + 1 + n by omega)
        -- `Q_nu (prefix_k ν) = (Q_nu ν).map prefix_k`
        have hpref : ∀ {a b : ℕ} (hab : a ≤ b) (ν : ProbDist (Bool × (Fin b → Bool))),
            Q_nu (ν.map (fun bx => (bx.1, vecPrefix bx.2 hab))) = (Q_nu ν).map (fun y => vecPrefix y hab) := by
          intro a b hab ν
          classical
          apply probDist_ext; intro ya
          let eC : (Fin b → Bool) ≃ ((Fin a → Bool) × (Fin (b - a) → Bool)) :=
            { toFun := fun c => (vecPrefix c hab, vecSlice c a (by omega))
              invFun := fun ⟨c1, c2⟩ i => if h : i.1 < a then c1 ⟨i.1, h⟩ else c2 ⟨i.1 - a, by omega⟩
              left_inv := fun c => funext fun i => by
                by_cases h : i.1 < a
                · simp [h, vecPrefix]
                · simp only [h, ↓reduceDIte, vecSlice]; congr 1; apply Fin.ext; dsimp only; omega
              right_inv := fun ⟨c1, c2⟩ => Prod.ext
                (funext fun i => by simp [vecPrefix, i.2])
                (funext fun i => by
                  have hnot : ¬ (a + i.1 < a) := by omega
                  simp only [vecSlice, hnot, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega) }
          have hout_pre : ∀ (s : Bool) (x : Fin b → Bool) (c1 : Fin a → Bool) (c2 : Fin (b - a) → Bool),
              vecPrefix (trapdoorOut s x (eC.symm (c1, c2))) hab = trapdoorOut s (vecPrefix x hab) c1 := by
            intro s x c1 c2
            have hst : ∀ j : Fin (a + 1),
                stateAt s x (eC.symm (c1, c2)) ⟨j.1, by omega⟩ = stateAt s (vecPrefix x hab) c1 j := by
              intro j; induction j using Fin.induction with
              | zero => rfl
              | succ i ihi =>
                have hidx : (⟨i.succ.1, by omega⟩ : Fin (b + 1)) = (⟨i.1, by omega⟩ : Fin b).succ :=
                  Fin.ext (by simp [Fin.val_succ])
                rw [hidx, stateAt_succ, stateAt_succ]
                have hcast : (⟨i.1, by omega⟩ : Fin b).castSucc = ⟨i.castSucc.1, by omega⟩ := rfl
                rw [hcast, ihi]; simp [eC, i.2, vecPrefix]
            funext i; unfold vecPrefix trapdoorOut
            have hc : (⟨i.1, by omega⟩ : Fin b).castSucc = ⟨i.castSucc.1, by omega⟩ := rfl
            rw [hc, hst i.castSucc]; simp [eC, i.2]; rfl
          have hL : (Q_nu (ν.map (fun bx => (bx.1, vecPrefix bx.2 hab)))).pmf ya =
              ∑ bx : Bool × (Fin b → Bool), ν.pmf bx *
                ∑ c1 : Fin a → Bool, (coinDist a).pmf c1 *
                  if trapdoorOut bx.1 (vecPrefix bx.2 hab) c1 = ya then (1 : ℝ) else 0 := by
            unfold Q_nu channelJointDistB ProbDist.snd ProbDist.map ProbDist.prod; dsimp only
            trans (∑ bxa : Bool × (Fin a → Bool),
                (∑ bx : Bool × (Fin b → Bool), if (bx.1, vecPrefix bx.2 hab) = bxa then ν.pmf bx else 0) *
                ∑ c1 : Fin a → Bool, (coinDist a).pmf c1 * if trapdoorOut bxa.1 bxa.2 c1 = ya then (1 : ℝ) else 0)
            · trans (∑ z : (Bool × (Fin a → Bool)) × (Fin a → Bool),
                  if trapdoorOut z.1.1 z.1.2 z.2 = ya then
                    (∑ bx : Bool × (Fin b → Bool), if (bx.1, vecPrefix bx.2 hab) = z.1 then ν.pmf bx else 0) *
                      (coinDist a).pmf z.2
                  else 0)
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun z _ => ?_
                rw [Finset.sum_eq_single z.1]
                · by_cases h : trapdoorOut z.1.1 z.1.2 z.2 = ya
                  · simp only [Prod.mk.injEq, true_and, h, ↓reduceIte]; congr 1; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
                  · simp [h]
                · intro bxa _ hne; simp [Ne.symm hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              · rw [Fintype.sum_prod_type]
                refine Finset.sum_congr rfl fun bxa _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c1 _ => by split_ifs <;> ring
            · simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun bx _ => ?_
              rw [Finset.sum_eq_single (bx.1, vecPrefix bx.2 hab)]
              · simp
              · intro bxa _ hne; simp [Ne.symm hne]
              · intro h; exact absurd (Finset.mem_univ _) h
          have hR : ((Q_nu ν).map (fun y => vecPrefix y hab)).pmf ya =
              ∑ bx : Bool × (Fin b → Bool), ν.pmf bx *
                ∑ c1 : Fin a → Bool, (coinDist a).pmf c1 *
                  if trapdoorOut bx.1 (vecPrefix bx.2 hab) c1 = ya then (1 : ℝ) else 0 := by
            unfold Q_nu channelJointDistB ProbDist.snd ProbDist.map ProbDist.prod; dsimp only
            trans (∑ z : (Bool × (Fin b → Bool)) × (Fin b → Bool),
                if vecPrefix (trapdoorOut z.1.1 z.1.2 z.2) hab = ya then ν.pmf z.1 * (coinDist b).pmf z.2 else 0)
            · trans (∑ yb : Fin b → Bool, ∑ bx : Bool × (Fin b → Bool),
                  ∑ z : (Bool × (Fin b → Bool)) × (Fin b → Bool),
                    if vecPrefix yb hab = ya then
                      if (z.1, trapdoorOut z.1.1 z.1.2 z.2) = (bx, yb) then ν.pmf z.1 * (coinDist b).pmf z.2 else 0
                    else 0)
              · refine Finset.sum_congr rfl fun yb _ => ?_
                by_cases hy : vecPrefix yb hab = ya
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
                  · intro yb _ hne; split_ifs with h1 h2
                    · exact absurd (Prod.mk.inj h2).2 hne.symm
                    · rfl
                    · rfl
                  · intro h; exact absurd (Finset.mem_univ _) h
                · intro bx _ hne; apply Finset.sum_eq_zero; intro yb _
                  split_ifs with h1 h2
                  · exact absurd (Prod.mk.inj h2).1 hne.symm
                  · rfl
                  · rfl
                · intro h; exact absurd (Finset.mem_univ _) h
            · rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun bx _ => ?_
              rw [← Fintype.sum_equiv eC.symm _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.mul_sum]
              refine Finset.sum_congr rfl fun c1 _ => ?_
              simp_rw [hout_pre, coinDist_pmf]
              have hpow : (1 / 2 : ℝ) ^ b = (1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ (b - a) := by
                rw [← pow_add]; congr 1; omega
              simp_rw [hpow]
              have hfac : ∀ c2 : Fin (b - a) → Bool,
                  (if trapdoorOut bx.1 (vecPrefix bx.2 hab) c1 = ya then
                    ν.pmf bx * ((1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ (b - a)) else 0) =
                  (1 / 2 : ℝ) ^ (b - a) * (ν.pmf bx * ((1 / 2 : ℝ) ^ a *
                    if trapdoorOut bx.1 (vecPrefix bx.2 hab) c1 = ya then (1 : ℝ) else 0)) := fun _ => by
                split_ifs <;> ring
              trans (∑ c2 : Fin (b - a) → Bool, (1 / 2 : ℝ) ^ (b - a) *
                  (ν.pmf bx * ((1 / 2 : ℝ) ^ a * if trapdoorOut bx.1 (vecPrefix bx.2 hab) c1 = ya then (1 : ℝ) else 0)))
              · exact Finset.sum_congr rfl fun c2 _ => hfac c2
              rw [← Finset.sum_mul]
              have hcard : (∑ _ : Fin (b - a) → Bool, (1 / 2 : ℝ) ^ (b - a)) = 1 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
                  nsmul_eq_mul]
                push_cast; rw [← mul_pow]; norm_num
              rw [hcard, one_mul]
          rw [hL, hR]
        have h1 := hpref (show m + n ≤ m + 1 + n by omega) (P.nu (m + 1 + n))
        rw [hcons] at h1
        unfold StationaryJointProcess.outDist
        rw [h1, map_comp_eq_cd]
        rfl
      have hcomp : (fun y : Fin (m + 1 + n) → Bool => vecSlice y (m + 1) (le_refl (m + 1 + n))) =
          (fun y' : Fin (m + n) → Bool => vecSlice y' m (le_refl (m + n))) ∘
          (Equiv.arrowCongr (finCongr (by omega : m + 1 + n - 1 = m + n)) (Equiv.refl Bool)) ∘
          vecTail := by
        funext y i; unfold vecSlice vecTail; congr 1; apply Fin.ext; simp [finCongr]; omega
      rw [hcomp, ← map_comp_eq_cd, ← map_comp_eq_cd]
      unfold StationaryJointProcess.outDist at hinit ⊢
      rw [← hshift, hinit, map_comp_eq_cd, map_comp_eq_cd]
      have hid : ((fun y' : Fin (m + n) → Bool => vecSlice y' m (le_refl (m + n))) ∘
          ⇑(Equiv.arrowCongr (finCongr (by omega : m + 1 + n - 1 = m + n)) (Equiv.refl Bool))) ∘
          ⇑(Equiv.arrowCongr (finCongr (by omega : m + n = m + 1 + n - 1)) (Equiv.refl Bool)) =
          fun y' : Fin (m + n) → Bool => vecSlice y' m (le_refl (m + n)) := by
        funext y i; rfl
      rw [hid]
      exact ih

/-- Stationarity of the box ball after `m` steps of `P`:
the output on the last `n` coordinates of `(P.nu m)` concatenated with an independent `νPi.snd`
equals `Q_nu ((P.nu 0).fst.prod νPi.snd)`. -/
lemma StationaryJointProcess.out_after_prefix_indep (P : StationaryJointProcess)
    (m n : ℕ) (νPi : ProbDist (Bool × (Fin n → Bool))) :
    let ν_join : ProbDist (Bool × (Fin (m + n) → Bool)) :=
      { pmf := fun ⟨b, x⟩ =>
          (P.nu m).pmf (b, vecPrefix x (Nat.le_add_right m n)) *
            νPi.snd.pmf (vecSlice x m (le_refl (m + n)))
        nonneg := fun ⟨b, x⟩ => mul_nonneg ((P.nu m).nonneg _) (νPi.snd.nonneg _)
        sum_one := by
          let e : ((Bool × (Fin m → Bool)) × (Fin n → Bool)) ≃ (Bool × (Fin (m + n) → Bool)) :=
            { toFun := fun ⟨⟨b, x1⟩, x2⟩ => (b, vecAppend x1 x2)
              invFun := fun ⟨b, x⟩ => ((b, vecPrefix x (Nat.le_add_right m n)), vecSlice x m (le_refl (m + n)))
              left_inv := fun ⟨⟨b, x1⟩, x2⟩ => Prod.ext (Prod.ext rfl (funext fun i => by
                change (if h : i.1 < m then x1 ⟨i.1, h⟩ else x2 ⟨i.1 - m, by omega⟩) = x1 i; rw [dif_pos i.2]))
                (funext fun i => by
                  have hnot : ¬ (m + i.1 < m) := by omega
                  change (if h : m + i.1 < m then x1 ⟨m + i.1, h⟩ else x2 ⟨m + i.1 - m, by omega⟩) = x2 i
                  rw [dif_neg hnot]; congr 1; apply Fin.ext; dsimp only; omega)
              right_inv := fun ⟨b, x⟩ => Prod.ext rfl (funext fun i => by
                by_cases h : i.1 < m
                · change (if h' : i.1 < m then x ⟨i.1, by omega⟩ else _) = x i; rw [dif_pos h]
                · change (if h' : i.1 < m then _ else x ⟨m + (i.1 - m), by omega⟩) = x i
                  rw [dif_neg h]; congr 1; apply Fin.ext; dsimp only; omega) }
          rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
          have hpmf : ∀ (p : Bool × (Fin m → Bool)) (x2 : Fin n → Bool),
              (P.nu m).pmf ((e (p, x2)).1, vecPrefix (e (p, x2)).2 (Nat.le_add_right m n)) *
                νPi.snd.pmf (vecSlice (e (p, x2)).2 m (le_refl (m + n))) =
              (P.nu m).pmf p * νPi.snd.pmf x2 := by
            intro ⟨b, x1⟩ x2
            have h1 : vecPrefix (vecAppend x1 x2) (Nat.le_add_right m n) = x1 :=
              funext fun i => by change (if h : i.1 < m then x1 ⟨i.1, h⟩ else _) = x1 i; rw [dif_pos i.2]
            have h2 : vecSlice (vecAppend x1 x2) m (le_refl (m + n)) = x2 :=
              funext fun i => by
                have hnot : ¬ (m + i.1 < m) := by omega
                change (if h : m + i.1 < m then _ else x2 ⟨m + i.1 - m, by omega⟩) = x2 i
                rw [dif_neg hnot]; congr 1; apply Fin.ext; dsimp only; omega
            change (P.nu m).pmf (b, vecPrefix (vecAppend x1 x2) _) * νPi.snd.pmf (vecSlice (vecAppend x1 x2) _ _) = _
            rw [h1, h2]
          simp_rw [hpmf, ← Finset.mul_sum, νPi.snd.sum_one, mul_one, (P.nu m).sum_one] }
    ν_join.snd = concatDist (P.nu m).snd νPi.snd ∧
      (Q_nu ν_join).map (fun y => vecSlice y m (le_refl (m + n))) = Q_nu ((P.nu 0).fst.prod νPi.snd) := by
  intro ν_join
  constructor
  · apply probDist_ext; intro x
    rw [concatDist_pmf]
    unfold ν_join ProbDist.snd; dsimp only
    rw [← Finset.sum_mul]
  · -- First show that `stateAt B X C (Fin.last m)` under `(P.nu m) × coinDist m` has law `(P.nu 0).fst`!
    have hball_stat : ∀ s : Bool,
        (∑ bx : Bool × (Fin m → Bool), (P.nu m).pmf bx *
          ∑ c : Fin m → Bool, (coinDist m).pmf c *
            if stateAt bx.1 bx.2 c (Fin.last m) = s then (1 : ℝ) else 0) =
        (P.nu 0).fst.pmf s := by
      induction m with
      | zero =>
        intro s
        unfold ProbDist.fst; dsimp only
        have h1 : ∀ bx : Bool × (Fin 0 → Bool),
            (∑ c : Fin 0 → Bool, (coinDist 0).pmf c * if stateAt bx.1 bx.2 c (Fin.last 0) = s then (1 : ℝ) else 0) =
            if bx.1 = s then 1 else 0 := by
          intro bx; rw [Finset.sum_eq_single (fun i : Fin 0 => i.elim0)]
          · simp [coinDist_pmf, stateAt_zero]
          · intro c _ hne; exact absurd (funext fun i => i.elim0) hne
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [h1]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
        · simp
        · intro b _ hne; apply Finset.sum_eq_zero; intro x _; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      | succ m ihm =>
        intro s
        have hstep0 : ∀ (σ : Bool × (Fin m → Bool)),
            flowOut (by omega : 1 ≤ m + 1) (P.nu (m + 1)) σ = (P.nu m).pmf σ := by
          intro σ
          by_cases hm0 : m = 0
          · subst hm0
            have hfb2 := P.flowBalanced 2 (le_refl 2)
            have h12 := P.consistent 1
            have hsum2 : ∑ x1 : Fin 1 → Bool, flowOut (by omega : 1 ≤ 2) (P.nu 2) (σ.1, x1) =
                ∑ x1 : Fin 1 → Bool, flowIn (P.nu 2) (σ.1, x1) :=
              Finset.sum_congr rfl fun x1 _ => hfb2 (σ.1, x1)
            have hL2 : (∑ x1 : Fin 1 → Bool, flowOut (by omega : 1 ≤ 2) (P.nu 2) (σ.1, x1)) =
                flowOut (by omega : 1 ≤ 1) (P.nu 1) σ := by
              rw [← h12]; unfold flowOut ProbDist.map; dsimp only
              rw [Finset.sum_comm]
              trans (∑ bx : Bool × (Fin 2 → Bool),
                  (if bx.1 = bx.2 ⟨0, by omega⟩ then if bx.1 = σ.1 then (P.nu 2).pmf bx else 0
                   else (1 / 2 : ℝ) * (P.nu 2).pmf bx))
              · refine Finset.sum_congr rfl fun bx _ => ?_
                rw [Finset.sum_eq_single (vecTail bx.2)]
                · simp only [↓reduceIte]; split_ifs <;> ring
                · intro x1 _ hne; simp [Ne.symm hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              · symm
                trans (∑ p : Bool × (Fin 2 → Bool), ∑ bx1 : Bool × (Fin 1 → Bool),
                    if vecTail bx1.2 = σ.2 then
                      if bx1.1 = bx1.2 ⟨0, by omega⟩ then
                        if bx1.1 = σ.1 then if (p.1, vecPrefix p.2 (Nat.le_succ 1)) = bx1 then (P.nu 2).pmf p else 0 else 0
                      else (1 / 2 : ℝ) * if (p.1, vecPrefix p.2 (Nat.le_succ 1)) = bx1 then (P.nu 2).pmf p else 0
                    else 0)
                · rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun bx1 _ => ?_
                  have ht0 : vecTail bx1.2 = σ.2 := funext fun i => i.elim0
                  simp only [ht0, ↓reduceIte]
                  by_cases h1 : bx1.1 = bx1.2 0
                  · by_cases h2 : bx1.1 = σ.1 <;> simp [h1, h2]
                  · simp only [h1, ↓reduceIte, Finset.sum_mul]
                    exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
                · refine Finset.sum_congr rfl fun p _ => ?_
                  rw [Finset.sum_eq_single (p.1, vecPrefix p.2 (Nat.le_succ 1))]
                  · have ht0 : vecTail (vecPrefix p.2 (Nat.le_succ 1)) = σ.2 := funext fun i => i.elim0
                    have h0 : vecPrefix p.2 (Nat.le_succ 1) 0 = p.2 0 := rfl
                    simp [ht0, h0]
                  · intro bx1 _ hne
                    have hne' : (p.1, vecPrefix p.2 (Nat.le_succ 1)) ≠ bx1 := Ne.symm hne
                    simp [hne']
                  · intro h; exact absurd (Finset.mem_univ _) h
            have hR2 : (∑ x1 : Fin 1 → Bool, flowIn (P.nu 2) (σ.1, x1)) = (P.nu 0).pmf σ := by
              have h02 := P.consistent_le (show 0 ≤ 2 by omega)
              rw [← h02]; unfold flowIn ProbDist.map; dsimp only
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.sum_eq_single (vecInit p.2)]
              · have hp0 : (p.1, vecPrefix p.2 (by omega : 0 ≤ 2)) = σ ↔ p.1 = σ.1 := by
                  constructor
                  · intro h; exact (Prod.mk.inj h).1
                  · intro h; exact Prod.ext h (funext fun i => i.elim0)
                by_cases h : p.1 = σ.1
                · rw [if_pos ⟨h, rfl⟩, if_pos (hp0.mpr h)]
                · rw [if_neg (fun h' => h h'.1), if_neg (mt hp0.mp h)]
              · intro x1 _ hne; simp [Ne.symm hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            linarith
          · have hfbm := P.flowBalanced (m + 1) (by omega)
            rw [hfbm σ, ← P.consistent m]
            unfold flowIn ProbDist.map; dsimp only
            refine Finset.sum_congr rfl fun p _ => ?_
            have heq : (p.1 = σ.1 ∧ vecInit p.2 = σ.2) ↔ (p.1, vecPrefix p.2 (Nat.le_succ m)) = σ := by
              have hvp : vecInit p.2 = vecPrefix p.2 (Nat.le_succ m) := funext fun i => rfl
              rw [hvp, Prod.ext_iff]
            by_cases h : p.1 = σ.1 ∧ vecInit p.2 = σ.2
            · rw [if_pos h, if_pos (heq.mp h)]
            · rw [if_neg h, if_neg (mt heq.mpr h)]
        -- Now split `c : Fin (m + 1) → Bool` into `(c 0, Fin.tail c)` and apply `hstep0` + `ihm`!
        rw [← ihm s]
        let eC : (Fin (m + 1) → Bool) ≃ (Bool × (Fin m → Bool)) :=
          { toFun := fun c => (c 0, Fin.tail c)
            invFun := fun p => Fin.cons p.1 p.2
            left_inv := fun c => Fin.cons_self_tail c
            right_inv := fun ⟨c0, ct⟩ => by simp }
        have hst_cons : ∀ (b : Bool) (x : Fin (m + 1) → Bool) (c0 : Bool) (ct : Fin m → Bool),
            stateAt b x (Fin.cons c0 ct) (Fin.last (m + 1)) =
              stateAt (trapdoorStep b (x 0) c0).2 (vecTail x) ct (Fin.last m) := by
          intro b x c0 ct
          have hpre : ∀ j : Fin (m + 1),
              stateAt b x (Fin.cons c0 ct) j.succ =
                stateAt (trapdoorStep b (x 0) c0).2 (vecTail x) ct j := by
            intro j; induction j using Fin.induction with
            | zero =>
              have h0 : (0 : Fin (m + 1)).succ = (0 : Fin (m + 1)).succ := rfl
              rw [stateAt_succ, stateAt_zero]; simp [Fin.cons]
            | succ a iha =>
              rw [stateAt_succ, stateAt_succ]
              have hcs : a.succ.castSucc = a.castSucc.succ := rfl
              rw [hcs, iha]; simp [Fin.cons, vecTail]; rfl
          exact hpre (Fin.last m)
        have hstep_sum : ∀ bx : Bool × (Fin (m + 1) → Bool),
            (∑ c : Fin (m + 1) → Bool, (coinDist (m + 1)).pmf c *
              if stateAt bx.1 bx.2 c (Fin.last (m + 1)) = s then (1 : ℝ) else 0) =
            ∑ s1 : Bool,
              (if bx.1 = bx.2 0 then (if bx.1 = s1 then (1 : ℝ) else 0) else 1 / 2) *
              ∑ ct : Fin m → Bool, (coinDist m).pmf ct *
                if stateAt s1 (vecTail bx.2) ct (Fin.last m) = s then (1 : ℝ) else 0 := by
          intro bx
          rw [← Fintype.sum_equiv eC.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
          simp only [eC, Equiv.coe_fn_symm_mk, hst_cons, coinDist_pmf, pow_succ', Fintype.sum_bool]
          cases hb : bx.1 <;> cases hx0 : bx.2 0 <;>
            (simp only [trapdoorStep, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
              Finset.mul_sum, zero_mul, one_mul, Finset.sum_const_zero, zero_add, add_zero];
             try (rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib];
                  refine Finset.sum_congr rfl fun ct _ => by ring);
             try (rw [← Finset.sum_add_distrib];
                  refine Finset.sum_congr rfl fun ct _ => by ring))
        simp_rw [hstep_sum]
        trans (∑ bx : Bool × (Fin (m + 1) → Bool), ∑ s1 : Bool,
            (P.nu (m + 1)).pmf bx * (if bx.1 = bx.2 0 then (if bx.1 = s1 then (1 : ℝ) else 0) else 1 / 2) *
            ∑ ct : Fin m → Bool, (coinDist m).pmf ct *
              if stateAt s1 (vecTail bx.2) ct (Fin.last m) = s then (1 : ℝ) else 0)
        · refine Finset.sum_congr rfl fun bx _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s1 _ => by ring
        trans (∑ σ : Bool × (Fin m → Bool), flowOut (by omega : 1 ≤ m + 1) (P.nu (m + 1)) σ *
            ∑ ct : Fin m → Bool, (coinDist m).pmf ct * if stateAt σ.1 σ.2 ct (Fin.last m) = s then (1 : ℝ) else 0)
        · unfold flowOut; simp_rw [Finset.sum_mul]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun bx _ => ?_
          conv_rhs => rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun s1 _ => ?_
          symm; dsimp only
          refine (Finset.sum_eq_single (vecTail bx.2 : Fin m → Bool) ?_ ?_).trans ?_
          · intro x' _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [↓reduceIte]; rfl
        · refine Finset.sum_congr rfl fun σ _ => by rw [hstep0 σ]
    -- Now compute `(Q_nu ν_join).map (vecSlice · m le_rfl)` by splitting coins into `(c1, c2)`!
    classical
    apply probDist_ext; intro y
    let eX : (Fin (m + n) → Bool) ≃ ((Fin m → Bool) × (Fin n → Bool)) :=
      { toFun := fun x => (vecPrefix x (Nat.le_add_right m n), vecSlice x m (le_refl (m + n)))
        invFun := fun p => vecAppend p.1 p.2
        left_inv := fun x => funext fun i => by
          by_cases h : i.1 < m
          · change (if h' : i.1 < m then x ⟨i.1, by omega⟩ else _) = x i; rw [dif_pos h]
          · change (if h' : i.1 < m then _ else x ⟨m + (i.1 - m), by omega⟩) = x i
            rw [dif_neg h]; congr 1; apply Fin.ext; dsimp only; omega
        right_inv := fun ⟨x1, x2⟩ => Prod.ext
          (funext fun i => by change (if h : i.1 < m then x1 ⟨i.1, h⟩ else _) = x1 i; rw [dif_pos i.2])
          (funext fun i => by
            have hnot : ¬ (m + i.1 < m) := by omega
            change (if h : m + i.1 < m then _ else x2 ⟨m + i.1 - m, by omega⟩) = x2 i
            rw [dif_neg hnot]; congr 1; apply Fin.ext; dsimp only; omega) }
    have hLHS : ((Q_nu ν_join).map (fun ymn => vecSlice ymn m (le_refl (m + n)))).pmf y =
        ∑ bx : Bool × (Fin m → Bool), (P.nu m).pmf bx *
          ∑ c1 : Fin m → Bool, (coinDist m).pmf c1 *
            ∑ x2 : Fin n → Bool, νPi.snd.pmf x2 *
              ∑ c2 : Fin n → Bool, (coinDist n).pmf c2 *
                if trapdoorOut (stateAt bx.1 bx.2 c1 (Fin.last m)) x2 c2 = y then (1 : ℝ) else 0 := by
      unfold Q_nu channelJointDistB ProbDist.snd ProbDist.map ProbDist.prod; dsimp only
      trans (∑ z : (Bool × (Fin (m + n) → Bool)) × (Fin (m + n) → Bool),
          if vecSlice (trapdoorOut z.1.1 z.1.2 z.2) m (le_refl (m + n)) = y then
            ν_join.pmf z.1 * (coinDist (m + n)).pmf z.2
          else 0)
      · trans (∑ ymn : Fin (m + n) → Bool, ∑ bx : Bool × (Fin (m + n) → Bool),
            ∑ z : (Bool × (Fin (m + n) → Bool)) × (Fin (m + n) → Bool),
              if vecSlice ymn m (le_refl (m + n)) = y then
                if (z.1, trapdoorOut z.1.1 z.1.2 z.2) = (bx, ymn) then
                  ν_join.pmf z.1 * (coinDist (m + n)).pmf z.2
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
            · intro ymn _ hne; split_ifs with h1 h2
              · exact absurd (Prod.mk.inj h2).2 hne.symm
              · rfl
              · rfl
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro bx _ hne; apply Finset.sum_eq_zero; intro ymn _
            split_ifs with h1 h2
            · exact absurd (Prod.mk.inj h2).1 hne.symm
            · rfl
            · rfl
          · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        have hreidx : ∀ b : Bool,
            (∑ x : Fin (m + n) → Bool, ∑ c : Fin (m + n) → Bool,
              if vecSlice (trapdoorOut b x c) m (le_refl (m + n)) = y then
                ν_join.pmf (b, x) * (coinDist (m + n)).pmf c else 0) =
            ∑ x1 : Fin m → Bool, (P.nu m).pmf (b, x1) *
              ∑ c1 : Fin m → Bool, (coinDist m).pmf c1 *
                ∑ x2 : Fin n → Bool, νPi.snd.pmf x2 *
                  ∑ c2 : Fin n → Bool, (coinDist n).pmf c2 *
                    if trapdoorOut (stateAt b x1 c1 (Fin.last m)) x2 c2 = y then (1 : ℝ) else 0 := by
          intro b
          rw [← Fintype.sum_equiv eX.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x1 _ => ?_
          simp_rw [← Fintype.sum_equiv eX.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c1 _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x2 _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c2 _ => ?_
          have hout : vecSlice (trapdoorOut b (eX.symm (x1, x2)) (eX.symm (c1, c2))) m (le_refl (m + n)) =
              trapdoorOut (stateAt b x1 c1 (Fin.last m)) x2 c2 := by
            rw [trapdoorOut_vecSlice (le_refl (m + n))]
            have hpre : ∀ j : Fin (m + 1),
                stateAt b (eX.symm (x1, x2)) (eX.symm (c1, c2)) ⟨j.1, by omega⟩ = stateAt b x1 c1 j := by
              intro j; induction j using Fin.induction with
              | zero => rfl
              | succ a iha =>
                have hidx : (⟨a.succ.1, by omega⟩ : Fin (m + n + 1)) = (⟨a.1, by omega⟩ : Fin (m + n)).succ :=
                  Fin.ext (by simp [Fin.val_succ])
                rw [hidx, stateAt_succ, stateAt_succ]
                have hcast : (⟨a.1, by omega⟩ : Fin (m + n)).castSucc = ⟨a.castSucc.1, by omega⟩ := rfl
                rw [hcast, iha]
                have hx1 : eX.symm (x1, x2) ⟨a.1, by omega⟩ = x1 a := by
                  change (if h : a.1 < m then x1 ⟨a.1, h⟩ else _) = x1 a; rw [dif_pos a.2]
                have hc1 : eX.symm (c1, c2) ⟨a.1, by omega⟩ = c1 a := by
                  change (if h : a.1 < m then c1 ⟨a.1, h⟩ else _) = c1 a; rw [dif_pos a.2]
                rw [hx1, hc1]
            have hst : stateAt b (eX.symm (x1, x2)) (eX.symm (c1, c2)) ⟨m, by omega⟩ = stateAt b x1 c1 (Fin.last m) :=
              hpre (Fin.last m)
            have hx2 : vecSlice (eX.symm (x1, x2)) m (le_refl (m + n)) = x2 := (eX.right_inv (x1, x2)) |> congrArg Prod.snd
            have hc2 : vecSlice (eX.symm (c1, c2)) m (le_refl (m + n)) = c2 := (eX.right_inv (c1, c2)) |> congrArg Prod.snd
            rw [hst, hx2, hc2]
          have hpmf_j : ν_join.pmf (b, eX.symm (x1, x2)) = (P.nu m).pmf (b, x1) * νPi.snd.pmf x2 := by
            have h1 : vecPrefix (eX.symm (x1, x2)) (Nat.le_add_right m n) = x1 :=
              (eX.right_inv (x1, x2)) |> congrArg Prod.fst
            have h2 : vecSlice (eX.symm (x1, x2)) m (le_refl (m + n)) = x2 :=
              (eX.right_inv (x1, x2)) |> congrArg Prod.snd
            change (P.nu m).pmf (b, vecPrefix (eX.symm (x1, x2)) _) * νPi.snd.pmf (vecSlice (eX.symm (x1, x2)) _ _) = _
            rw [h1, h2]
          have hcoin : (coinDist (m + n)).pmf (eX.symm (c1, c2)) = (coinDist m).pmf c1 * (coinDist n).pmf c2 := by
            simp [coinDist_pmf, pow_add]
          rw [hout, hpmf_j, hcoin]; split_ifs <;> ring
        simp_rw [hreidx]
        rw [Fintype.sum_prod_type]
        rfl
    rw [hLHS]
    -- Collapse `stateAt bx.1 bx.2 c1 (Fin.last m)` into `∑ s : Bool` and apply `hball_stat`!
    let f : Bool → ℝ := fun s =>
      ∑ x2 : Fin n → Bool, νPi.snd.pmf x2 *
        ∑ c2 : Fin n → Bool, (coinDist n).pmf c2 * if trapdoorOut s x2 c2 = y then (1 : ℝ) else 0
    have hsplit_s : (∑ bx : Bool × (Fin m → Bool), (P.nu m).pmf bx *
        ∑ c1 : Fin m → Bool, (coinDist m).pmf c1 * f (stateAt bx.1 bx.2 c1 (Fin.last m))) =
        ∑ s : Bool, (P.nu 0).fst.pmf s * f s := by
      have h1 : ∀ (bx : Bool × (Fin m → Bool)) (c1 : Fin m → Bool),
          f (stateAt bx.1 bx.2 c1 (Fin.last m)) =
            ∑ s : Bool, (if stateAt bx.1 bx.2 c1 (Fin.last m) = s then (1 : ℝ) else 0) * f s := by
        intro bx c1; rw [Finset.sum_eq_single (stateAt bx.1 bx.2 c1 (Fin.last m))]
        · simp
        · intro s _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h1, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext c1; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← hball_stat s, Finset.sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun bx _ => ?_
      have hfs : (∑ c1 : Fin m → Bool, (P.nu m).pmf bx * ((coinDist m).pmf c1 *
            ((if stateAt bx.1 bx.2 c1 (Fin.last m) = s then (1 : ℝ) else 0) * f s))) =
          ((P.nu m).pmf bx * ∑ c1 : Fin m → Bool, (coinDist m).pmf c1 *
            (if stateAt bx.1 bx.2 c1 (Fin.last m) = s then (1 : ℝ) else 0)) * f s := by
        have h1 : ∀ c1 : Fin m → Bool,
            (P.nu m).pmf bx * ((coinDist m).pmf c1 * ((if stateAt bx.1 bx.2 c1 (Fin.last m) = s then (1 : ℝ) else 0) * f s)) =
            (P.nu m).pmf bx * ((coinDist m).pmf c1 * (if stateAt bx.1 bx.2 c1 (Fin.last m) = s then (1 : ℝ) else 0)) * f s :=
          fun _ => by ring
        simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum]
      exact hfs
    change (∑ bx : Bool × (Fin m → Bool), (P.nu m).pmf bx *
        ∑ c1 : Fin m → Bool, (coinDist m).pmf c1 * f (stateAt bx.1 bx.2 c1 (Fin.last m))) = _
    rw [hsplit_s]
    -- Show `RHS = ∑ s : Bool, (P.nu 0).fst.pmf s * f s`!
    symm
    unfold Q_nu channelJointDistB ProbDist.snd ProbDist.map ProbDist.prod; dsimp only
    trans (∑ z : (Bool × (Fin n → Bool)) × (Fin n → Bool),
        if trapdoorOut z.1.1 z.1.2 z.2 = y then
          (P.nu 0).fst.pmf z.1.1 * νPi.snd.pmf z.1.2 * (coinDist n).pmf z.2
        else 0)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_eq_single z.1]
      · simp only [Prod.mk.injEq, true_and, ProbDist.snd, Fintype.sum_bool]
      · intro bx _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ => ?_
      unfold f; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x2 _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c2 _ => by split_ifs <;> ring

end InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket
