import InfoTheory.Bridge.CoverThomas
import InfoTheory.Bridge.Coding
import InfoTheory.Bridge.Mathlib
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Moments.SubGaussian

/-!
# Discrete Core Lemmas for RDP Under Limited Randomness

Kernel-verified finite-alphabet information-theoretic lemmas:
- **Lemma 1** (`lem:sl-kl`, discrete version): chain rule for relative entropy against a product
  law, superadditivity of KL against a product reference, and single-letterization
  `I(Z_T; V, T) + D(Q_{Z_T} ‖ P_X) ≤ (1/n)(I(Z^n; V) + D(Q_{Z^n} ‖ P_X^{⊗n}))`.
- **Lemma 3** (`lem:tv-sc`, finite-alphabet version, Cuff 2013):
  `E[TV(F, ν^{⊗n})] ≤ P(i(U^n; T^n) > nα) + (1/2) √(2^(nα) / N)`.
- **Lemma 4** (`lem:kl-sc`, finite-alphabet version): Unified Jensen KL soft-covering bound
  `E[D(F ‖ ν^{⊗n})] ≤ E[log₂(1 + 2^(i(U^n; T^n)) / N)]`, plus
  (i) `limsup (1/n) E[D(F ‖ ν^{⊗n})] ≤ [I(U; T) - S]_+`, and
  (ii) exponential decay whenever `S > I(U; T)`.
- **Entropy continuity under TV** (via maximal coupling and Fano's inequality).
- **Likelihood-encoder TV identity**: `TV(Π, Q) = TV(Q_{X^n, K}, P_X^{⊗n} × P_K)`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.RdpLimitedCommonRandomness

section DiscreteAux

open Classical

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

private lemma probDist_ext {δ : Type*} [Fintype δ] {P Q : ProbDist δ}
    (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P; cases Q; congr; funext a; exact h a

private lemma klDivergence_eq_sum {δ : Type*} [Fintype δ] (P Q : ProbDist δ) :
    klDivergence P Q = ∑ a : δ, P.pmf a * log2 (P.pmf a / Q.pmf a) := by
  unfold klDivergence
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h
  · have h0 : P.pmf a = 0 := le_antisymm h (P.nonneg a); simp [h0]
  · rfl

/-- A discrete channel (Markov kernel) from `α` to `β`. -/
abbrev Channel (α β : Type*) [Fintype α] [Fintype β] := α → ProbDist β

/-- Joint distribution formed by passing `P : ProbDist α` through channel `W : Channel α β`. -/
def jointOfChannel (P : ProbDist α) (W : Channel α β) : ProbDist (α × β) where
  pmf p := P.pmf p.1 * (W p.1).pmf p.2
  nonneg p := mul_nonneg (P.nonneg p.1) ((W p.1).nonneg p.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, (W _).sum_one, mul_one]
    exact P.sum_one

/-- Output marginal `ν(b) = ∑_a P(a) W(b | a)`. -/
def outputMarginal (P : ProbDist α) (W : Channel α β) : ProbDist β :=
  (jointOfChannel P W).snd

lemma outputMarginal_pmf (P : ProbDist α) (W : Channel α β) (b : β) :
    (outputMarginal P W).pmf b = ∑ a : α, P.pmf a * (W a).pmf b := rfl

lemma absCont_channel_outputMarginal (P : ProbDist α) (W : Channel α β) {a : α}
    (ha : 0 < P.pmf a) : AbsCont (W a) (outputMarginal P W) := by
  intro b hb
  rw [outputMarginal_pmf] at hb
  have hterm : P.pmf a * (W a).pmf b = 0 :=
    le_antisymm
      ((Finset.single_le_sum (fun x _ => mul_nonneg (P.nonneg x) ((W x).nonneg b))
        (Finset.mem_univ a)).trans hb.le)
      (mul_nonneg (P.nonneg a) ((W a).nonneg b))
  exact (mul_eq_zero.mp hterm).resolve_left (ne_of_gt ha)

/-- Conditional distribution `Q_{· | V = v}` given `v` with `Q.snd.pmf v > 0`, defaulting to `Q.fst`
when `Q.snd.pmf v = 0`. -/
noncomputable def condFst (Q : ProbDist (α × β)) (v : β) : ProbDist α := by
  classical
  exact if hv : 0 < Q.snd.pmf v then
    { pmf := fun a => Q.pmf (a, v) / Q.snd.pmf v
      nonneg := fun a => div_nonneg (Q.nonneg (a, v)) hv.le
      sum_one := by
        rw [← Finset.sum_div]
        exact div_self (ne_of_gt hv) }
  else Q.fst

lemma condFst_pmf_of_pos (Q : ProbDist (α × β)) {v : β} (hv : 0 < Q.snd.pmf v) (a : α) :
    (condFst Q v).pmf a = Q.pmf (a, v) / Q.snd.pmf v := by
  unfold condFst; simp [hv]

lemma joint_pmf_eq_snd_mul_condFst (Q : ProbDist (α × β)) (a : α) (v : β) :
    Q.pmf (a, v) = Q.snd.pmf v * (condFst Q v).pmf a := by
  by_cases hv : 0 < Q.snd.pmf v
  · rw [condFst_pmf_of_pos Q hv, mul_div_cancel₀ _ (ne_of_gt hv)]
  · have hv0 : Q.snd.pmf v = 0 := le_antisymm (not_lt.mp hv) (Q.snd.nonneg v)
    rw [hv0, zero_mul]
    exact le_antisymm
      ((Finset.single_le_sum (fun x _ => Q.nonneg (x, v)) (Finset.mem_univ a)).trans hv0.le)
      (Q.nonneg (a, v))

lemma absCont_condFst_fst (Q : ProbDist (α × β)) {v : β} (hv : 0 < Q.snd.pmf v) :
    AbsCont (condFst Q v) Q.fst := by
  intro a ha
  rw [condFst_pmf_of_pos Q hv]
  have h0 : Q.pmf (a, v) = 0 :=
    le_antisymm
      ((Finset.single_le_sum (fun y _ => Q.nonneg (a, y)) (Finset.mem_univ v)).trans ha.le)
      (Q.nonneg (a, v))
  simp [h0]

/-- Product-channel `W^{⊗n}(b^n | a^n)`. -/
def prodChannel (W : Channel α β) (n : ℕ) : Channel (Fin n → α) (Fin n → β) :=
  fun a => {
    pmf := fun b => ∏ t : Fin n, (W (a t)).pmf (b t)
    nonneg := fun b => Finset.prod_nonneg fun t _ => (W (a t)).nonneg (b t)
    sum_one := by
      have := (Fintype.prod_sum fun (t : Fin n) (x : β) => (W (a t)).pmf x).symm
      rw [this]
      exact Finset.prod_eq_one fun t _ => (W (a t)).sum_one
  }

lemma outputMarginal_prodChannel (P : ProbDist α) (W : Channel α β) (n : ℕ) :
    outputMarginal (iidDist P n) (prodChannel W n) = iidDist (outputMarginal P W) n := by
  apply probDist_ext; intro b
  rw [outputMarginal_pmf]
  change (∑ a : Fin n → α, (∏ t : Fin n, P.pmf (a t)) * (∏ t : Fin n, (W (a t)).pmf (b t))) =
    ∏ t : Fin n, ∑ x : α, P.pmf x * (W x).pmf (b t)
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun (t : Fin n) (x : α) => P.pmf x * (W x).pmf (b t)).symm

/-- `n`-th coordinate marginal of `R : ProbDist (Fin n → α)`. -/
noncomputable def coordMarginal {n : ℕ} (R : ProbDist (Fin n → α)) (t : Fin n) : ProbDist α :=
  R.map (fun z => z t)

lemma coordMarginal_pmf {n : ℕ} (R : ProbDist (Fin n → α)) (t : Fin n) (x : α) :
    (coordMarginal R t).pmf x = ∑ z : Fin n → α, if z t = x then R.pmf z else 0 := by
  unfold coordMarginal ProbDist.map
  rfl

lemma absCont_coordMarginal_of_iid {n : ℕ} {PX : ProbDist α} {R : ProbDist (Fin n → α)}
    (hac : AbsCont R (iidDist PX n)) (t : Fin n) : AbsCont (coordMarginal R t) PX := by
  intro x hx
  rw [coordMarginal_pmf]
  apply Finset.sum_eq_zero
  intro z _
  by_cases hz : z t = x
  · rw [if_pos hz]
    apply hac z
    change (∏ s : Fin n, PX.pmf (z s)) = 0
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by rwa [hz])
  · rw [if_neg hz]

/-- Mixture distribution `∑_i w_i P_i`. -/
def mixtureDist {ι : Type*} [Fintype ι] (w : ProbDist ι) (P : ι → ProbDist α) : ProbDist α where
  pmf a := ∑ i : ι, w.pmf i * (P i).pmf a
  nonneg a := Finset.sum_nonneg fun i _ => mul_nonneg (w.nonneg i) ((P i).nonneg a)
  sum_one := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (P _).sum_one, mul_one]
    exact w.sum_one

/-- Convexity of `klDivergence (· ‖ Q)` on finite alphabets (when each component is `≪ Q`). -/
theorem klDivergence_mixture_le {ι : Type*} [Fintype ι] (w : ProbDist ι) (P : ι → ProbDist α)
    (Q : ProbDist α) (hac : ∀ i, 0 < w.pmf i → AbsCont (P i) Q) :
    klDivergence (mixtureDist w P) Q ≤ ∑ i : ι, w.pmf i * klDivergence (P i) Q := by
  simp_rw [klDivergence_eq_sum]
  have hlog_eq : ∀ a : α, (mixtureDist w P).pmf a * log2 ((mixtureDist w P).pmf a / Q.pmf a) ≤
      ∑ i : ι, w.pmf i * ((P i).pmf a * log2 ((P i).pmf a / Q.pmf a)) := by
    intro a
    by_cases hQ : Q.pmf a = 0
    · have hm0 : (mixtureDist w P).pmf a = 0 := by
        apply Finset.sum_eq_zero; intro i _
        by_cases hi : 0 < w.pmf i
        · simp [hac i hi a hQ]
        · simp [le_antisymm (not_lt.mp hi) (w.nonneg i)]
      have hrhs : ∑ i : ι, w.pmf i * ((P i).pmf a * log2 ((P i).pmf a / Q.pmf a)) = 0 := by
        apply Finset.sum_eq_zero; intro i _
        by_cases hi : 0 < w.pmf i
        · simp [hac i hi a hQ]
        · simp [le_antisymm (not_lt.mp hi) (w.nonneg i)]
      simp [hm0, hrhs]
    · have hQ_pos : 0 < Q.pmf a := lt_of_le_of_ne (Q.nonneg a) (Ne.symm hQ)
      -- Apply Jensen to convex `t ↦ t log₂ t` on `t_i = P_i(a) / Q(a)`
      have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t * log2 t) := by
        have := Real.convexOn_mul_log
        have hln2 : 0 < Real.log 2 := Real.log_pos one_lt_two
        refine ⟨convex_Ici 0, fun x hx y hy s t hs ht hst => ?_⟩
        have h := this.2 hx hy hs ht hst
        simp only [smul_eq_mul, log2] at h ⊢
        calc (s * x + t * y) * (Real.log (s * x + t * y) / Real.log 2)
            = ((s * x + t * y) * Real.log (s * x + t * y)) / Real.log 2 := by ring
          _ ≤ (s * (x * Real.log x) + t * (y * Real.log y)) / Real.log 2 :=
              div_le_div_of_nonneg_right h hln2.le
          _ = s * (x * (Real.log x / Real.log 2)) + t * (y * (Real.log y / Real.log 2)) := by ring
      have hj := hconv.map_sum_le (t := Finset.univ) (w := w.pmf)
        (p := fun i => (P i).pmf a / Q.pmf a)
        (fun i _ => w.nonneg i) w.sum_one
        (fun i _ => div_nonneg ((P i).nonneg a) hQ_pos.le)
      simp only [smul_eq_mul] at hj
      have hsum_eq : ∑ i : ι, w.pmf i * ((P i).pmf a / Q.pmf a) =
          (mixtureDist w P).pmf a / Q.pmf a := by
        change ∑ i : ι, w.pmf i * ((P i).pmf a / Q.pmf a) = (∑ i : ι, w.pmf i * (P i).pmf a) / Q.pmf a
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsum_eq] at hj
      have hmul := mul_le_mul_of_nonneg_left hj hQ_pos.le
      calc (mixtureDist w P).pmf a * log2 ((mixtureDist w P).pmf a / Q.pmf a)
          = Q.pmf a * ((mixtureDist w P).pmf a / Q.pmf a * log2 ((mixtureDist w P).pmf a / Q.pmf a)) := by
            field_simp
        _ ≤ Q.pmf a * ∑ i : ι, w.pmf i * ((P i).pmf a / Q.pmf a * log2 ((P i).pmf a / Q.pmf a)) := hmul
        _ = ∑ i : ι, w.pmf i * ((P i).pmf a * log2 ((P i).pmf a / Q.pmf a)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; field_simp
  calc ∑ a : α, (mixtureDist w P).pmf a * log2 ((mixtureDist w P).pmf a / Q.pmf a)
      ≤ ∑ a : α, ∑ i : ι, w.pmf i * ((P i).pmf a * log2 ((P i).pmf a / Q.pmf a)) :=
        Finset.sum_le_sum fun a _ => hlog_eq a
    _ = ∑ i : ι, w.pmf i * ∑ a : α, (P i).pmf a * log2 ((P i).pmf a / Q.pmf a) := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum]

/-! ### 1. Lemma 1 (`lem:sl-kl`, discrete finite-alphabet version) -/

/-- Exact chain-rule identity (eq. `eq:kl-chain`) for finite alphabets:
`E_V[D(Q_{Z | V} ‖ P)] = I_Q(Z; V) + D(Q_Z ‖ P)`. -/
theorem kl_chain_discrete (Q : ProbDist (α × β)) (P : ProbDist α) (hac : AbsCont Q.fst P) :
    ∑ v : β, Q.snd.pmf v * klDivergence (condFst Q v) P =
      mutualInfo Q + klDivergence Q.fst P := by
  have hmi : mutualInfo Q = ∑ v : β, Q.snd.pmf v * klDivergence (condFst Q v) Q.fst := by
    simp_rw [klDivergence_eq_sum]
    unfold mutualInfo shannonEntropy
    have hsum1 : ∑ a : α, negPLogP (Q.fst.pmf a) =
        ∑ p : α × β, Q.pmf p * (-log2 (Q.fst.pmf p.1)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      change negPLogP (Q.fst.pmf a) = ∑ b : β, Q.pmf (a, b) * (-log2 (Q.fst.pmf a))
      rw [← Finset.sum_mul]
      change negPLogP (Q.fst.pmf a) = Q.fst.pmf a * (-log2 (Q.fst.pmf a))
      unfold negPLogP; split_ifs with h
      · have h0 : Q.fst.pmf a = 0 := le_antisymm h (Q.fst.nonneg a); simp [h0]
      · ring
    have hsum2 : (∑ p : α × β, negPLogP (Q.pmf p)) - (∑ v : β, negPLogP (Q.snd.pmf v)) =
        ∑ p : α × β, if 0 < Q.pmf p then Q.pmf p * (-log2 (Q.pmf p / Q.snd.pmf p.2)) else 0 := by
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      have : ∑ v : β, ((∑ a : α, negPLogP (Q.pmf (a, v))) - negPLogP (Q.snd.pmf v)) =
          ∑ v : β, ∑ a : α, if 0 < Q.pmf (a, v) then Q.pmf (a, v) * (-log2 (Q.pmf (a, v) / Q.snd.pmf v)) else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hv : 0 < Q.snd.pmf v
        · have hvsum : negPLogP (Q.snd.pmf v) = ∑ a : α, Q.pmf (a, v) * (-log2 (Q.snd.pmf v)) := by
            rw [← Finset.sum_mul]
            change negPLogP (Q.snd.pmf v) = Q.snd.pmf v * (-log2 (Q.snd.pmf v))
            unfold negPLogP; rw [if_neg (not_le.mpr hv)]; ring
          rw [hvsum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases ha : 0 < Q.pmf (a, v)
          · unfold negPLogP; rw [if_neg (not_le.mpr ha), if_pos ha]
            rw [log2_div_pos ha hv]; ring
          · have h0 : Q.pmf (a, v) = 0 := le_antisymm (not_lt.mp ha) (Q.nonneg (a, v))
            simp [negPLogP, h0, ha]
        · have hv0 : Q.snd.pmf v = 0 := le_antisymm (not_lt.mp hv) (Q.snd.nonneg v)
          have hall : ∀ a : α, Q.pmf (a, v) = 0 := fun a =>
            le_antisymm
              ((Finset.single_le_sum (fun x _ => Q.nonneg (x, v)) (Finset.mem_univ a)).trans hv0.le)
              (Q.nonneg (a, v))
          simp [negPLogP, hv0, hall]
      rw [← Finset.sum_comm (f := fun a v => negPLogP (Q.pmf (a, v)))] at *
      -- align sums
      calc ∑ a : α, (∑ v : β, negPLogP (Q.pmf (a, v))) - ∑ v : β, negPLogP (Q.snd.pmf v)
          = ∑ v : β, ((∑ a : α, negPLogP (Q.pmf (a, v))) - negPLogP (Q.snd.pmf v)) := by
            rw [Finset.sum_sub_distrib, Finset.sum_comm]
        _ = ∑ v : β, ∑ a : α, if 0 < Q.pmf (a, v) then Q.pmf (a, v) * (-log2 (Q.pmf (a, v) / Q.snd.pmf v)) else 0 := this
        _ = ∑ p : α × β, if 0 < Q.pmf p then Q.pmf p * (-log2 (Q.pmf p / Q.snd.pmf p.2)) else 0 := by
            rw [Fintype.sum_prod_type, Finset.sum_comm]
    -- Rewrite RHS `∑ v, Q_V(v) D(Q_{Z|v} ‖ Q_Z)`
    have hrhs : ∑ v : β, Q.snd.pmf v * ∑ a : α, (condFst Q v).pmf a * log2 ((condFst Q v).pmf a / Q.fst.pmf a) =
        ∑ p : α × β, if 0 < Q.pmf p then Q.pmf p * (log2 (Q.pmf p / Q.snd.pmf p.2) - log2 (Q.fst.pmf p.1)) else 0 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : 0 < Q.pmf (a, v)
      · have hv : 0 < Q.snd.pmf v :=
          lt_of_lt_of_le ha (Finset.single_le_sum (fun x _ => Q.nonneg (x, v)) (Finset.mem_univ a))
        have hfx : 0 < Q.fst.pmf a :=
          lt_of_lt_of_le ha (Finset.single_le_sum (fun y _ => Q.nonneg (a, y)) (Finset.mem_univ v))
        rw [if_pos ha, condFst_pmf_of_pos Q hv, ← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hv)]
        rw [log2_div_pos (div_pos ha hv) hfx]
      · have h0 : Q.pmf (a, v) = 0 := le_antisymm (not_lt.mp ha) (Q.nonneg (a, v))
        by_cases hv : 0 < Q.snd.pmf v
        · rw [if_neg ha, condFst_pmf_of_pos Q hv, h0]; simp
        · have hv0 : Q.snd.pmf v = 0 := le_antisymm (not_lt.mp hv) (Q.snd.nonneg v)
          simp [ha, hv0]
    rw [hrhs]
    have hsum1' : ∑ a : α, negPLogP (Q.fst.pmf a) =
        ∑ p : α × β, if 0 < Q.pmf p then Q.pmf p * (-log2 (Q.fst.pmf p.1)) else 0 := by
      rw [hsum1]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : 0 < Q.pmf p
      · rw [if_pos hp]
      · have h0 : Q.pmf p = 0 := le_antisymm (not_lt.mp hp) (Q.nonneg p); simp [hp, h0]
    have hgoal_rew : (∑ a : α, negPLogP (Q.fst.pmf a)) + (∑ v : β, negPLogP (Q.snd.pmf v)) -
        (∑ p : α × β, negPLogP (Q.pmf p)) =
        (∑ p : α × β, if 0 < Q.pmf p then Q.pmf p * (-log2 (Q.fst.pmf p.1)) else 0) -
        (∑ p : α × β, if 0 < Q.pmf p then Q.pmf p * (-log2 (Q.pmf p / Q.snd.pmf p.2)) else 0) := by
      linarith [hsum1', hsum2]
    rw [hgoal_rew, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> ring
  rw [hmi]
  simp_rw [klDivergence_eq_sum]
  -- Combine LHS and RHS pointwise
  have h1 : ∑ v : β, Q.snd.pmf v * ∑ a : α, (condFst Q v).pmf a * log2 ((condFst Q v).pmf a / P.pmf a) =
      ∑ v : β, Q.snd.pmf v * ∑ a : α, (condFst Q v).pmf a * log2 ((condFst Q v).pmf a / Q.fst.pmf a) +
      ∑ a : α, Q.fst.pmf a * log2 (Q.fst.pmf a / P.pmf a) := by
    have hsplit : ∀ v : β, Q.snd.pmf v * ∑ a : α, (condFst Q v).pmf a * log2 ((condFst Q v).pmf a / P.pmf a) =
        Q.snd.pmf v * ∑ a : α, (condFst Q v).pmf a * log2 ((condFst Q v).pmf a / Q.fst.pmf a) +
        ∑ a : α, Q.pmf (a, v) * log2 (Q.fst.pmf a / P.pmf a) := by
      intro v
      by_cases hv : 0 < Q.snd.pmf v
      · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : 0 < Q.pmf (a, v)
        · have hfx : 0 < Q.fst.pmf a :=
            lt_of_lt_of_le ha (Finset.single_le_sum (fun y _ => Q.nonneg (a, y)) (Finset.mem_univ v))
          have hP_pos : 0 < P.pmf a := by
            by_contra hnp
            have := hac a (le_antisymm (not_lt.mp hnp) (P.nonneg a))
            linarith
          have hc_pos : 0 < (condFst Q v).pmf a := by
            rw [condFst_pmf_of_pos Q hv]; exact div_pos ha hv
          have hlog : log2 ((condFst Q v).pmf a / P.pmf a) =
              log2 ((condFst Q v).pmf a / Q.fst.pmf a) + log2 (Q.fst.pmf a / P.pmf a) := by
            rw [← log2_mul_pos (div_pos hc_pos hfx) (div_pos hfx hP_pos)]
            congr 1; field_simp
          rw [hlog, joint_pmf_eq_snd_mul_condFst Q a v]; ring
        · have h0 : Q.pmf (a, v) = 0 := le_antisymm (not_lt.mp ha) (Q.nonneg (a, v))
          have hc0 : (condFst Q v).pmf a = 0 := by rw [condFst_pmf_of_pos Q hv, h0, zero_div]
          simp [h0, hc0]
      · have hv0 : Q.snd.pmf v = 0 := le_antisymm (not_lt.mp hv) (Q.snd.nonneg v)
        have hall : ∀ a : α, Q.pmf (a, v) = 0 := fun a =>
          le_antisymm
            ((Finset.single_le_sum (fun x _ => Q.nonneg (x, v)) (Finset.mem_univ a)).trans hv0.le)
            (Q.nonneg (a, v))
        simp [hv0, hall]
    calc ∑ v : β, Q.snd.pmf v * ∑ a : α, (condFst Q v).pmf a * log2 ((condFst Q v).pmf a / P.pmf a)
        = ∑ v : β, (Q.snd.pmf v * ∑ a : α, (condFst Q v).pmf a * log2 ((condFst Q v).pmf a / Q.fst.pmf a) +
            ∑ a : α, Q.pmf (a, v) * log2 (Q.fst.pmf a / P.pmf a)) := Finset.sum_congr rfl fun v _ => hsplit v
      _ = ∑ v : β, Q.snd.pmf v * ∑ a : α, (condFst Q v).pmf a * log2 ((condFst Q v).pmf a / Q.fst.pmf a) +
            ∑ v : β, ∑ a : α, Q.pmf (a, v) * log2 (Q.fst.pmf a / P.pmf a) := Finset.sum_add_distrib
      _ = _ := by
          congr 1; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_mul]; rfl
  exact h1

/-- Superadditivity of KL divergence against a product reference measure:
`∑_t D(R_t ‖ P) ≤ D(R ‖ P^{⊗n})`. -/
theorem klDivergence_superadd_prod {n : ℕ} (R : ProbDist (Fin n → α)) (P : ProbDist α)
    (hac : AbsCont R (iidDist P n)) :
    ∑ t : Fin n, klDivergence (coordMarginal R t) P ≤ klDivergence R (iidDist P n) := by
  let M : ProbDist (Fin n → α) := {
    pmf := fun z => ∏ t : Fin n, (coordMarginal R t).pmf (z t)
    nonneg := fun z => Finset.prod_nonneg fun t _ => (coordMarginal R t).nonneg (z t)
    sum_one := by
      have := (Fintype.prod_sum fun (t : Fin n) (x : α) => (coordMarginal R t).pmf x).symm
      rw [this]
      exact Finset.prod_eq_one fun t _ => (coordMarginal R t).sum_one
  }
  have hac_M : AbsCont R M := by
    intro z hz
    change (∏ t : Fin n, (coordMarginal R t).pmf (z t)) = 0 at hz
    obtain ⟨t, _, ht⟩ := Finset.prod_eq_zero_iff.mp hz
    rw [coordMarginal_pmf] at ht
    have hle := Finset.single_le_sum (f := fun w : Fin n → α => if w t = z t then R.pmf w else 0)
      (fun w _ => by by_cases h : w t = z t <;> [simp [h, R.nonneg w]; simp [h]])
      (Finset.mem_univ z)
    simp only [ite_true] at hle
    exact le_antisymm (hle.trans ht.le) (R.nonneg z)
  have hnonneg : 0 ≤ klDivergence R M := klDivergence_nonneg R M hac_M
  have hident : klDivergence R (iidDist P n) =
      klDivergence R M + ∑ t : Fin n, klDivergence (coordMarginal R t) P := by
    simp_rw [klDivergence_eq_sum]
    have hsplit : ∀ z : Fin n → α,
        R.pmf z * log2 (R.pmf z / (iidDist P n).pmf z) =
        R.pmf z * log2 (R.pmf z / M.pmf z) +
        ∑ t : Fin n, R.pmf z * log2 ((coordMarginal R t).pmf (z t) / P.pmf (z t)) := by
      intro z
      by_cases hz : 0 < R.pmf z
      · have hP_pos : ∀ t : Fin n, 0 < P.pmf (z t) := by
          intro t; by_contra hnp
          have h0 : P.pmf (z t) = 0 := le_antisymm (not_lt.mp hnp) (P.nonneg _)
          have := hac z (by
            change (∏ s : Fin n, P.pmf (z s)) = 0
            exact Finset.prod_eq_zero (Finset.mem_univ t) h0)
          linarith
        have hMt_pos : ∀ t : Fin n, 0 < (coordMarginal R t).pmf (z t) := fun t => by
          rw [coordMarginal_pmf]
          have hle := Finset.single_le_sum (f := fun w : Fin n → α => if w t = z t then R.pmf w else 0)
            (fun w _ => by by_cases h : w t = z t <;> [simp [h, R.nonneg w]; simp [h]])
            (Finset.mem_univ z)
          simp only [ite_true] at hle
          exact lt_of_lt_of_le hz hle
        have hM_pos : 0 < M.pmf z := by
          change 0 < ∏ t : Fin n, (coordMarginal R t).pmf (z t)
          exact Finset.prod_pos fun t _ => hMt_pos t
        have hPn_pos : 0 < (iidDist P n).pmf z := by
          change 0 < ∏ t : Fin n, P.pmf (z t)
          exact Finset.prod_pos fun t _ => hP_pos t
        rw [← Finset.mul_sum, ← mul_add]
        congr 1
        have hsum_log : ∑ t : Fin n, log2 ((coordMarginal R t).pmf (z t) / P.pmf (z t)) =
            log2 (M.pmf z / (iidDist P n).pmf z) := by
          unfold log2
          rw [← Finset.sum_div]
          congr 1
          change ∑ t : Fin n, Real.log ((coordMarginal R t).pmf (z t) / P.pmf (z t)) =
            Real.log ((∏ t : Fin n, (coordMarginal R t).pmf (z t)) / (∏ t : Fin n, P.pmf (z t)))
          rw [← Finset.prod_div_distrib, Real.log_prod]
          intro t _; exact ne_of_gt (div_pos (hMt_pos t) (hP_pos t))
        rw [hsum_log, ← log2_mul_pos (div_pos hz hM_pos) (div_pos hM_pos hPn_pos)]
        congr 1; field_simp
      · have h0 : R.pmf z = 0 := le_antisymm (not_lt.mp hz) (R.nonneg z)
        simp [h0]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hgroup : ∀ x : α, (coordMarginal R t).pmf x * log2 ((coordMarginal R t).pmf x / P.pmf x) =
        ∑ z : Fin n → α, if z t = x then R.pmf z * log2 ((coordMarginal R t).pmf (z t) / P.pmf (z t)) else 0 := by
      intro x
      rw [coordMarginal_pmf, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : z t = x
      · simp [hz, coordMarginal_pmf]
      · simp [hz]
    calc ∑ z : Fin n → α, R.pmf z * log2 ((coordMarginal R t).pmf (z t) / P.pmf (z t))
        = ∑ z : Fin n → α, ∑ x : α, if z t = x then R.pmf z * log2 ((coordMarginal R t).pmf (z t) / P.pmf (z t)) else 0 := by
          refine Finset.sum_congr rfl fun z _ => ?_; simp
      _ = ∑ x : α, ∑ z : Fin n → α, if z t = x then R.pmf z * log2 ((coordMarginal R t).pmf (z t) / P.pmf (z t)) else 0 :=
          Finset.sum_comm
      _ = ∑ x : α, (coordMarginal R t).pmf x * log2 ((coordMarginal R t).pmf x / P.pmf x) :=
          Finset.sum_congr rfl fun x _ => (hgroup x).symm
  linarith

/-- Time-shared single-letter joint distribution `(Z_T, (V, T))` for `T ~ Unif(Fin n)`. -/
noncomputable def timeShareDist {n : ℕ} (hn : 0 < n) (Q : ProbDist ((Fin n → α) × β)) :
    ProbDist (α × (β × Fin n)) :=
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  (Q.prod (ProbDist.uniform (α := Fin n))).map (fun p => (p.1.1 p.2, (p.1.2, p.2)))

lemma timeShareDist_fst_eq {n : ℕ} (hn : 0 < n) (Q : ProbDist ((Fin n → α) × β)) :
    (timeShareDist hn Q).fst =
      letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      mixtureDist (ProbDist.uniform (α := Fin n)) (fun t => coordMarginal Q.fst t) := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  apply probDist_ext; intro x
  simp only [ProbDist.fst, timeShareDist, ProbDist.map, mixtureDist, ProbDist.uniform,
    coordMarginal_pmf, ProbDist.prod]
  rw [Fintype.sum_prod_type]
  -- Group by `t` and `z`
  have hL : ∑ p : β × Fin n, ∑ w : ((Fin n → α) × β) × Fin n,
      (if (w.1.1 w.2, (w.1.2, w.2)) = (x, p) then Q.pmf w.1 * (1 / (n : ℝ)) else 0) =
      ∑ t : Fin n, (1 / (n : ℝ)) * ∑ z : Fin n → α, if z t = x then Q.fst.pmf z else 0 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp_rw [Fintype.sum_prod_type]
    have : ∀ v : β, ∑ z : Fin n → α, ∑ v' : β, ∑ t' : Fin n,
        (if (z t', (v', t')) = (x, (v, t)) then Q.pmf (z, v') * (1 / (n : ℝ)) else 0) =
        ∑ z : Fin n → α, if z t = x then Q.pmf (z, v) * (1 / (n : ℝ)) else 0 := by
      intro v
      refine Finset.sum_congr rfl fun z _ => ?_
      have h1 : ∀ v' : β, ∑ t' : Fin n,
          (if (z t', (v', t')) = (x, (v, t)) then Q.pmf (z, v') * (1 / (n : ℝ)) else 0) =
          if v' = v then (if z t = x then Q.pmf (z, v) * (1 / (n : ℝ)) else 0) else 0 := by
        intro v'
        have : ∀ t' : Fin n, (if (z t', (v', t')) = (x, (v, t)) then Q.pmf (z, v') * (1 / (n : ℝ)) else 0) =
            if t' = t then (if v' = v ∧ z t = x then Q.pmf (z, v) * (1 / (n : ℝ)) else 0) else 0 := by
          intro t'; by_cases ht : t' = t <;> by_cases hv : v' = v <;> by_cases hz : z t = x <;> simp_all
        simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        by_cases hv : v' = v <;> by_cases hz : z t = x <;> simp_all
      simp_rw [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp_rw [this]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : z t = x
    · simp only [hz, ite_true, ← Finset.sum_mul]
      rw [mul_comm]; rfl
    · simp [hz]
  convert hL using 1
  · rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Prod.mk.injEq, Fintype.card_fin]
  · simp [ProbDist.fst]

/-- **Lemma 1 (`lem:sl-kl`, discrete finite-alphabet version):**
Single-letterization of relative entropy against a product law `P^{⊗n}`. -/
theorem single_letter_kl_discrete {n : ℕ} (hn : 0 < n) (Q : ProbDist ((Fin n → α) × β))
    (P : ProbDist α) (hac : AbsCont Q.fst (iidDist P n)) :
    let QT := timeShareDist hn Q
    mutualInfo QT + klDivergence QT.fst P ≤
      (1 / (n : ℝ)) * mutualInfo Q + (1 / (n : ℝ)) * klDivergence Q.fst (iidDist P n) ∧
    klDivergence QT.fst P ≤ (1 / (n : ℝ)) * klDivergence Q.fst (iidDist P n) := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  dsimp only
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  set QT := timeShareDist hn Q
  have hfst_eq : QT.fst = mixtureDist (ProbDist.uniform (α := Fin n)) (fun t => coordMarginal Q.fst t) :=
    timeShareDist_fst_eq hn Q
  have hac_t : ∀ t : Fin n, AbsCont (coordMarginal Q.fst t) P :=
    fun t => absCont_coordMarginal_of_iid hac t
  have hac_QT : AbsCont QT.fst P := by
    rw [hfst_eq]; intro x hx
    change ∑ t : Fin n, (ProbDist.uniform (α := Fin n)).pmf t * (coordMarginal Q.fst t).pmf x = 0
    exact Finset.sum_eq_zero fun t _ => by simp [hac_t t x hx]
  have hmarg : klDivergence QT.fst P ≤ (1 / (n : ℝ)) * klDivergence Q.fst (iidDist P n) := by
    rw [hfst_eq]
    calc klDivergence (mixtureDist (ProbDist.uniform (α := Fin n)) (fun t => coordMarginal Q.fst t)) P
        ≤ ∑ t : Fin n, (ProbDist.uniform (α := Fin n)).pmf t * klDivergence (coordMarginal Q.fst t) P :=
          klDivergence_mixture_le _ _ _ (fun t _ => hac_t t)
      _ = (1 / (n : ℝ)) * ∑ t : Fin n, klDivergence (coordMarginal Q.fst t) P := by
          simp [ProbDist.uniform, Fintype.card_fin, ← Finset.mul_sum]
      _ ≤ (1 / (n : ℝ)) * klDivergence Q.fst (iidDist P n) :=
          mul_le_mul_of_nonneg_left (klDivergence_superadd_prod Q.fst P hac) (by positivity)
  have hchain_n := kl_chain_discrete Q (iidDist P n) hac
  have hchain_T := kl_chain_discrete QT P hac_QT
  -- Show `QT.snd = Q.snd × Unif(Fin n)` and `condFst QT (v, t) = coordMarginal (condFst Q v) t`
  have hsnd_QT : ∀ v : β, ∀ t : Fin n, QT.snd.pmf (v, t) = Q.snd.pmf v * (1 / (n : ℝ)) := by
    intro v t
    simp only [QT, ProbDist.snd, timeShareDist, ProbDist.map, ProbDist.prod, ProbDist.uniform,
      Fintype.card_fin]
    calc ∑ x : α, ∑ w : ((Fin n → α) × β) × Fin n,
          (if (w.1.1 w.2, (w.1.2, w.2)) = (x, (v, t)) then Q.pmf w.1 * (1 / (n : ℝ)) else 0)
        = ∑ w : ((Fin n → α) × β) × Fin n,
          ∑ x : α, (if (w.1.1 w.2, (w.1.2, w.2)) = (x, (v, t)) then Q.pmf w.1 * (1 / (n : ℝ)) else 0) :=
          Finset.sum_comm
      _ = ∑ w : ((Fin n → α) × β) × Fin n,
          if w.1.2 = v ∧ w.2 = t then Q.pmf w.1 * (1 / (n : ℝ)) else 0 := by
          refine Finset.sum_congr rfl fun w _ => ?_
          by_cases hw : w.1.2 = v ∧ w.2 = t
          · simp [hw]
          · simp [hw]
      _ = ∑ z : Fin n → α, Q.pmf (z, v) * (1 / (n : ℝ)) := by
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun z _ => ?_
          have h1 : ∀ v' : β, ∑ t' : Fin n,
              (if v' = v ∧ t' = t then Q.pmf (z, v') * (1 / (n : ℝ)) else 0) =
              if v' = v then Q.pmf (z, v) * (1 / (n : ℝ)) else 0 := by
            intro v'; by_cases hv : v' = v <;> simp [hv]
          simp_rw [h1, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      _ = Q.snd.pmf v * (1 / (n : ℝ)) := by rw [← Finset.sum_mul]; rfl
  have hcond_QT : ∀ v : β, ∀ t : Fin n, 0 < Q.snd.pmf v →
      condFst QT (v, t) = coordMarginal (condFst Q v) t := by
    intro v t hv
    have hvt_pos : 0 < QT.snd.pmf (v, t) := by rw [hsnd_QT]; positivity
    apply probDist_ext; intro x
    rw [condFst_pmf_of_pos QT hvt_pos, hsnd_QT, coordMarginal_pmf]
    simp only [QT, timeShareDist, ProbDist.map, ProbDist.prod, ProbDist.uniform, Fintype.card_fin]
    have hnum : ∑ w : ((Fin n → α) × β) × Fin n,
        (if (w.1.1 w.2, (w.1.2, w.2)) = (x, (v, t)) then Q.pmf w.1 * (1 / (n : ℝ)) else 0) =
        (∑ z : Fin n → α, if z t = x then Q.pmf (z, v) else 0) * (1 / (n : ℝ)) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun z _ => ?_
      have h1 : ∀ v' : β, ∑ t' : Fin n,
          (if (z t', (v', t')) = (x, (v, t)) then Q.pmf (z, v') * (1 / (n : ℝ)) else 0) =
          if v' = v then (if z t = x then Q.pmf (z, v) * (1 / (n : ℝ)) else 0) else 0 := by
        intro v'
        have : ∀ t' : Fin n, (if (z t', (v', t')) = (x, (v, t)) then Q.pmf (z, v') * (1 / (n : ℝ)) else 0) =
            if t' = t then (if v' = v ∧ z t = x then Q.pmf (z, v) * (1 / (n : ℝ)) else 0) else 0 := by
          intro t'; by_cases ht : t' = t <;> by_cases hv' : v' = v <;> by_cases hz : z t = x <;> simp_all
        simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        by_cases hv' : v' = v <;> by_cases hz : z t = x <;> simp_all
      simp_rw [h1, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      split_ifs <;> ring
    rw [hnum]
    have hinv_ne : (1 / (n : ℝ)) ≠ 0 := by positivity
    rw [mul_div_mul_right _ _ hinv_ne, Finset.sum_div]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> [exact (condFst_pmf_of_pos Q hv z).symm; simp]
  refine ⟨?_, hmarg⟩
  rw [← hchain_T, ← mul_add, ← hchain_n]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  by_cases hv : 0 < Q.snd.pmf v
  · have hsuper := klDivergence_superadd_prod (condFst Q v) P
      (fun z hz => absCont_condFst_fst Q hv z (hac z hz))
    calc ∑ t : Fin n, QT.snd.pmf (v, t) * klDivergence (condFst QT (v, t)) P
        = ∑ t : Fin n, Q.snd.pmf v * (1 / (n : ℝ)) * klDivergence (coordMarginal (condFst Q v) t) P :=
          Finset.sum_congr rfl fun t _ => by rw [hsnd_QT, hcond_QT v t hv]
      _ = (1 / (n : ℝ)) * (Q.snd.pmf v * ∑ t : Fin n, klDivergence (coordMarginal (condFst Q v) t) P) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ => by ring
      _ ≤ (1 / (n : ℝ)) * (Q.snd.pmf v * klDivergence (condFst Q v) (iidDist P n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsuper hv.le) (by positivity)
  · have hv0 : Q.snd.pmf v = 0 := le_antisymm (not_lt.mp hv) (Q.snd.nonneg v)
    simp [hsnd_QT, hv0]

/-! ### 2. Soft-Covering Output Mixture & Lemma 3 (`lem:tv-sc`, finite-alphabet version) -/

/-- Uniform output mixture induced by codebook `c : Fin N → α` through channel `W`. -/
noncomputable def codebookMixture {N : ℕ} (hN : 0 < N) (W : Channel α β)
    (c : Fin N → α) : ProbDist β where
  pmf b := (1 / (N : ℝ)) * ∑ j : Fin N, (W (c j)).pmf b
  nonneg b := mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => (W (c j)).nonneg b)
  sum_one := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [(W _).sum_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    field_simp

/-- Expectation of `f : α → ℝ` under `P : ProbDist α`. -/
def expectDist (P : ProbDist α) (f : α → ℝ) : ℝ := ∑ a : α, P.pmf a * f a

/-- Likelihood ratio `r(a, b) = W(b | a) / ν(b)` (0 when `ν(b) = 0`). -/
noncomputable def likelihoodRatio (P : ProbDist α) (W : Channel α β) (a : α) (b : β) : ℝ :=
  if (outputMarginal P W).pmf b = 0 then 0 else (W a).pmf b / (outputMarginal P W).pmf b

/-- Information density `i(a; b) = log₂(W(b | a) / ν(b))` (0 when ratio is 0). -/
noncomputable def infoDensity (P : ProbDist α) (W : Channel α β) (a : α) (b : β) : ℝ :=
  log2 (likelihoodRatio P W a b)

lemma expectDist_likelihoodRatio (P : ProbDist α) (W : Channel α β) {b : β}
    (hb : 0 < (outputMarginal P W).pmf b) :
    expectDist P (fun a => likelihoodRatio P W a b) = 1 := by
  unfold expectDist likelihoodRatio
  simp only [ne_of_gt hb, ite_false]
  calc ∑ a : α, P.pmf a * ((W a).pmf b / (outputMarginal P W).pmf b)
      = (∑ a : α, P.pmf a * (W a).pmf b) / (outputMarginal P W).pmf b := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun a _ => by ring
    _ = (outputMarginal P W).pmf b / (outputMarginal P W).pmf b := rfl
    _ = 1 := div_self (ne_of_gt hb)

lemma expectDist_codebook_eval {N : ℕ} (P : ProbDist α) (f : α → ℝ) (j : Fin N) :
    expectDist (iidDist P N) (fun c => f (c j)) = expectDist P f := by
  unfold expectDist
  have := iidDist_sum_coord P f j
  simpa [Finset.sum_mul] using this

lemma expectDist_codebook_two_eval {N : ℕ} (P : ProbDist α) (f g : α → ℝ) {j k : Fin N}
    (hjk : j ≠ k) :
    expectDist (iidDist P N) (fun c => f (c j) * g (c k)) = expectDist P f * expectDist P g := by
  unfold expectDist
  exact iidDist_sum_two_coords P f g hjk

/-- **Lemma 3 (`lem:tv-sc`, finite-alphabet version, Cuff 2013):**
For any finite-alphabet `P : ProbDist α`, channel `W : Channel α β`, `N ≥ 1`, and `τ > 0`:
`E_{c ~ P^{⊗N}}[TV(F_c, ν)] ≤ P(r(U, T) > τ) + (1/2) √(τ / N)`.
(Instantiate `P := P_U^{⊗n}`, `W := W^{⊗n}`, `τ := 2^{nα}` to get the `n`-letter bound.) -/
theorem tv_soft_covering_finite {N : ℕ} (hN : 0 < N) (P : ProbDist α) (W : Channel α β)
    {τ : ℝ} (hτ : 0 < τ) :
    expectDist (iidDist P N) (fun c => tvDistance (codebookMixture hN W c) (outputMarginal P W)) ≤
      (∑ p : α × β, if likelihoodRatio P W p.1 p.2 > τ then (jointOfChannel P W).pmf p else 0) +
      (1 / 2 : ℝ) * Real.sqrt (τ / (N : ℝ)) := by
  set ν := outputMarginal P W
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  -- Split `r = r₁ + r₂` at threshold `τ`
  let r : α → β → ℝ := likelihoodRatio P W
  let r₁ : α → β → ℝ := fun a b => if r a b ≤ τ then r a b else 0
  let r₂ : α → β → ℝ := fun a b => if r a b > τ then r a b else 0
  have hr_split : ∀ a b, r a b = r₁ a b + r₂ a b := fun a b => by
    dsimp only [r₁, r₂]; split_ifs with h1 h2
    · linarith
    · ring
    · ring
    · linarith
  have hr_nn : ∀ a b, 0 ≤ r a b := fun a b => by
    dsimp only [r, likelihoodRatio]; split_ifs
    · exact le_rfl
    · exact div_nonneg ((W a).nonneg b) (ν.nonneg b)
  have hr1_nn : ∀ a b, 0 ≤ r₁ a b := fun a b => by dsimp only [r₁]; split_ifs <;> [exact hr_nn a b; exact le_rfl]
  have hr2_nn : ∀ a b, 0 ≤ r₂ a b := fun a b => by dsimp only [r₂]; split_ifs <;> [exact hr_nn a b; exact le_rfl]
  have hr1_le : ∀ a b, r₁ a b ≤ τ := fun a b => by dsimp only [r₁]; split_ifs with h <;> [exact h; exact hτ.le]
  let F₁ : (Fin N → α) → β → ℝ := fun c b => (1 / (N : ℝ)) * ∑ j : Fin N, r₁ (c j) b
  let F₂ : (Fin N → α) → β → ℝ := fun c b => (1 / (N : ℝ)) * ∑ j : Fin N, r₂ (c j) b
  let μ₁ : β → ℝ := fun b => expectDist P (fun a => r₁ a b)
  let μ₂ : β → ℝ := fun b => expectDist P (fun a => r₂ a b)
  have hμ_sum : ∀ b : β, 0 < ν.pmf b → μ₁ b + μ₂ b = 1 := fun b hb => by
    dsimp only [μ₁, μ₂, expectDist]
    rw [← Finset.sum_add_distrib]
    have : ∑ a : α, (P.pmf a * r₁ a b + P.pmf a * r₂ a b) = ∑ a : α, P.pmf a * r a b :=
      Finset.sum_congr rfl fun a _ => by rw [← mul_add, ← hr_split]
    rw [this]
    exact expectDist_likelihoodRatio P W hb
  have hμ1_le1 : ∀ b : β, μ₁ b ≤ 1 := fun b => by
    by_cases hb : 0 < ν.pmf b
    · have h2 : 0 ≤ μ₂ b := Finset.sum_nonneg fun a _ => mul_nonneg (P.nonneg a) (hr2_nn a b)
      linarith [hμ_sum b hb]
    · have hb0 : ν.pmf b = 0 := le_antisymm (not_lt.mp hb) (ν.nonneg b)
      have h0 : μ₁ b = 0 := Finset.sum_eq_zero fun a _ => by
        dsimp only [r₁, r, likelihoodRatio]
        change P.pmf a * (if (if ν.pmf b = 0 then 0 else (W a).pmf b / ν.pmf b) ≤ τ then
          (if ν.pmf b = 0 then 0 else (W a).pmf b / ν.pmf b) else 0) = 0
        rw [hb0]; simp [hτ.le]
      linarith
  have hμ1_nn : ∀ b : β, 0 ≤ μ₁ b := fun b =>
    Finset.sum_nonneg fun a _ => mul_nonneg (P.nonneg a) (hr1_nn a b)
  have hstep1 : ∀ c : Fin N → α, 0 < (iidDist P N).pmf c →
      2 * tvDistance (codebookMixture hN W c) ν ≤
      ∑ b : β, ν.pmf b * (|F₁ c b - μ₁ b| + F₂ c b + (1 - μ₁ b)) := by
    intro c hc
    have hcj_pos : ∀ j : Fin N, 0 < P.pmf (c j) := by
      intro j; by_contra hnp
      have h0 : P.pmf (c j) = 0 := le_antisymm (not_lt.mp hnp) (P.nonneg _)
      have : (iidDist P N).pmf c = 0 := Finset.prod_eq_zero (Finset.mem_univ j) h0
      linarith
    unfold tvDistance
    have hmul : 2 * ((1 / 2 : ℝ) * ∑ b : β, |(codebookMixture hN W c).pmf b - ν.pmf b|) =
        ∑ b : β, |(codebookMixture hN W c).pmf b - ν.pmf b| := by ring
    rw [hmul]
    refine Finset.sum_le_sum fun b _ => ?_
    by_cases hb : 0 < ν.pmf b
    · have heq_mix : (codebookMixture hN W c).pmf b = ν.pmf b * (F₁ c b + F₂ c b) := by
        dsimp only [codebookMixture, F₁, F₂]
        rw [← mul_add, ← Finset.sum_add_distrib]
        have : ∑ j : Fin N, (r₁ (c j) b + r₂ (c j) b) = ∑ j : Fin N, r (c j) b :=
          Finset.sum_congr rfl fun j _ => (hr_split _ _).symm
        rw [this, mul_left_comm]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hne : ν.pmf b ≠ 0 := ne_of_gt hb
        have hmul_c : ν.pmf b * r (c j) b = (W (c j)).pmf b := by
          change ν.pmf b * (if ν.pmf b = 0 then 0 else (W (c j)).pmf b / ν.pmf b) = (W (c j)).pmf b
          rw [if_neg hne]; field_simp [hne]
        rw [hmul_c]
      rw [heq_mix, show ν.pmf b * (F₁ c b + F₂ c b) - ν.pmf b = ν.pmf b * (F₁ c b + F₂ c b - 1) by ring,
          abs_mul, abs_of_pos hb]
      apply mul_le_mul_of_nonneg_left _ hb.le
      have hF2_nn : 0 ≤ F₂ c b := mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hr2_nn _ _)
      have h1m : 0 ≤ 1 - μ₁ b := by linarith [hμ1_le1 b]
      calc |F₁ c b + F₂ c b - 1| = |(F₁ c b - μ₁ b) + (F₂ c b - (1 - μ₁ b))| := by ring_nf
        _ ≤ |F₁ c b - μ₁ b| + |F₂ c b - (1 - μ₁ b)| := abs_add_le _ _
        _ ≤ |F₁ c b - μ₁ b| + (|F₂ c b| + |1 - μ₁ b|) := by
            linarith [abs_sub (F₂ c b) (1 - μ₁ b)]
        _ = |F₁ c b - μ₁ b| + F₂ c b + (1 - μ₁ b) := by
            rw [abs_of_nonneg hF2_nn, abs_of_nonneg h1m]; ring
    · have hb0 : ν.pmf b = 0 := le_antisymm (not_lt.mp hb) (ν.nonneg b)
      have hW0 : ∀ j : Fin N, (W (c j)).pmf b = 0 := fun j =>
        absCont_channel_outputMarginal P W (hcj_pos j) b hb0
      have hmix0 : (codebookMixture hN W c).pmf b = 0 := by
        dsimp only [codebookMixture]
        simp [hW0]
      simp [hmix0, hb0]
  -- Take expectation over `c ~ P^{⊗N}`
  have hexp_le : 2 * expectDist (iidDist P N) (fun c => tvDistance (codebookMixture hN W c) ν) ≤
      ∑ b : β, ν.pmf b * (expectDist (iidDist P N) (fun c => |F₁ c b - μ₁ b|) +
        expectDist (iidDist P N) (fun c => F₂ c b) + (1 - μ₁ b)) := by
    have hL : 2 * expectDist (iidDist P N) (fun c => tvDistance (codebookMixture hN W c) ν) =
        expectDist (iidDist P N) (fun c => 2 * tvDistance (codebookMixture hN W c) ν) := by
      unfold expectDist; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [hL]
    calc expectDist (iidDist P N) (fun c => 2 * tvDistance (codebookMixture hN W c) ν)
        ≤ expectDist (iidDist P N) (fun c =>
            ∑ b : β, ν.pmf b * (|F₁ c b - μ₁ b| + F₂ c b + (1 - μ₁ b))) := by
          unfold expectDist
          refine Finset.sum_le_sum fun c _ => ?_
          by_cases hc : 0 < (iidDist P N).pmf c
          · exact mul_le_mul_of_nonneg_left (hstep1 c hc) hc.le
          · have h0 : (iidDist P N).pmf c = 0 := le_antisymm (not_lt.mp hc) ((iidDist P N).nonneg c)
            simp [h0]
      _ = ∑ b : β, ν.pmf b * (expectDist (iidDist P N) (fun c => |F₁ c b - μ₁ b|) +
            expectDist (iidDist P N) (fun c => F₂ c b) + (1 - μ₁ b)) := by
          unfold expectDist
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp_rw [← mul_assoc, mul_comm ((iidDist P N).pmf _) (ν.pmf b), mul_assoc, ← Finset.mul_sum]
          congr 1
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          rw [← Finset.sum_mul, (iidDist P N).sum_one, one_mul]
  -- Bound `E[F₂ c b] = μ₂ b = 1 - μ₁ b` when `ν(b) > 0`
  have hexp_F2 : ∀ b : β, expectDist (iidDist P N) (fun c => F₂ c b) = μ₂ b := by
    intro b
    unfold F₂ expectDist
    simp_rw [← mul_assoc, mul_comm ((iidDist P N).pmf _) (1 / (N : ℝ)), mul_assoc,
      ← Finset.mul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ j : Fin N, ∑ c : Fin N → α, (iidDist P N).pmf c * r₂ (c j) b = μ₂ b := fun j =>
      expectDist_codebook_eval P (fun a => r₂ a b) j
    have hsum_j : ∑ y : Fin N, ∑ x : Fin N → α, 1 / (N : ℝ) * ((iidDist P N).pmf x * r₂ (x y) b) =
        1 / (N : ℝ) * ∑ y : Fin N, ∑ x : Fin N → α, (iidDist P N).pmf x * r₂ (x y) b := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    rw [hsum_j]
    simp_rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hexp_F1_var : ∀ b : β,
      expectDist (iidDist P N) (fun c => |F₁ c b - μ₁ b|) ≤ Real.sqrt (τ * μ₁ b / (N : ℝ)) := by
    intro b
    -- By Cauchy-Schwarz: `E[|X|] ≤ √(E[X²])`
    have hcs : expectDist (iidDist P N) (fun c => |F₁ c b - μ₁ b|) ≤
        Real.sqrt (expectDist (iidDist P N) (fun c => (F₁ c b - μ₁ b) ^ 2)) := by
      have hsq : (expectDist (iidDist P N) (fun c => |F₁ c b - μ₁ b|)) ^ 2 ≤
          expectDist (iidDist P N) (fun c => (F₁ c b - μ₁ b) ^ 2) := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun c : Fin N → α => Real.sqrt ((iidDist P N).pmf c))
          (fun c : Fin N → α => Real.sqrt ((iidDist P N).pmf c) * |F₁ c b - μ₁ b|)
        have hL : ∑ c : Fin N → α, Real.sqrt ((iidDist P N).pmf c) *
            (Real.sqrt ((iidDist P N).pmf c) * |F₁ c b - μ₁ b|) =
            expectDist (iidDist P N) (fun c => |F₁ c b - μ₁ b|) := by
          unfold expectDist
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [← mul_assoc, Real.mul_self_sqrt ((iidDist P N).nonneg c)]
        have hR1 : ∑ c : Fin N → α, (Real.sqrt ((iidDist P N).pmf c)) ^ 2 = 1 := by
          simp_rw [Real.sq_sqrt ((iidDist P N).nonneg _)]; exact (iidDist P N).sum_one
        have hR2 : ∑ c : Fin N → α, (Real.sqrt ((iidDist P N).pmf c) * |F₁ c b - μ₁ b|) ^ 2 =
            expectDist (iidDist P N) (fun c => (F₁ c b - μ₁ b) ^ 2) := by
          unfold expectDist
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [mul_pow, Real.sq_sqrt ((iidDist P N).nonneg c), sq_abs]
        rw [hL, hR1, hR2, one_mul] at h
        exact h
      exact Real.le_sqrt_of_sq_le hsq
    -- Compute variance of `F₁ c b = (1/N) ∑_j r₁(c_j, b)`
    have hvar_eq : expectDist (iidDist P N) (fun c => (F₁ c b - μ₁ b) ^ 2) =
        (expectDist P (fun a => (r₁ a b - μ₁ b) ^ 2)) / (N : ℝ) := by
      let g : α → ℝ := fun a => r₁ a b - μ₁ b
      have hg_mean : expectDist P g = 0 := by
        unfold g expectDist
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, P.sum_one, one_mul]
        exact sub_self _
      have hdiff : ∀ c : Fin N → α, F₁ c b - μ₁ b = (1 / (N : ℝ)) * ∑ j : Fin N, g (c j) := by
        intro c; unfold F₁ g
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
        field_simp
      have hexpand : ∀ c : Fin N → α, (F₁ c b - μ₁ b) ^ 2 =
          (1 / (N : ℝ)) ^ 2 * ∑ j : Fin N, ∑ k : Fin N, g (c j) * g (c k) := by
        intro c; rw [hdiff c, mul_pow, sq (∑ j : Fin N, g (c j)), Finset.sum_mul_sum]
      calc expectDist (iidDist P N) (fun c => (F₁ c b - μ₁ b) ^ 2)
          = (1 / (N : ℝ)) ^ 2 * ∑ j : Fin N, ∑ k : Fin N,
              expectDist (iidDist P N) (fun c => g (c j) * g (c k)) := by
            unfold expectDist
            simp_rw [hexpand, ← mul_assoc, mul_comm ((iidDist P N).pmf _) ((1 / (N : ℝ)) ^ 2),
              mul_assoc, ← Finset.mul_sum]
            congr 1
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
        _ = (1 / (N : ℝ)) ^ 2 * ∑ j : Fin N, expectDist P (fun a => (g a) ^ 2) := by
            congr 1; refine Finset.sum_congr rfl fun j _ => ?_
            calc ∑ k : Fin N, expectDist (iidDist P N) (fun c => g (c j) * g (c k))
                = expectDist (iidDist P N) (fun c => g (c j) * g (c j)) := by
                  refine Finset.sum_eq_single j (fun k _ hkj => ?_) (fun h => (h (Finset.mem_univ j)).elim)
                  rw [expectDist_codebook_two_eval P g g (Ne.symm hkj), hg_mean, zero_mul]
              _ = expectDist P (fun a => (g a) ^ 2) := by
                  have h := expectDist_codebook_eval P (fun a => (g a) ^ 2) j
                  simp only [← sq] at h ⊢
                  exact h
        _ = (expectDist P (fun a => (g a) ^ 2)) / (N : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp
    have hvar_le : expectDist P (fun a => (r₁ a b - μ₁ b) ^ 2) ≤ τ * μ₁ b := by
      have h1 : expectDist P (fun a => (r₁ a b - μ₁ b) ^ 2) =
          expectDist P (fun a => (r₁ a b) ^ 2) - (μ₁ b) ^ 2 := by
        unfold expectDist
        simp_rw [sub_sq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have hmid : ∑ a : α, P.pmf a * (2 * r₁ a b * μ₁ b) = 2 * (μ₁ b) ^ 2 := by
          have : ∀ a : α, P.pmf a * (2 * r₁ a b * μ₁ b) = (2 * μ₁ b) * (P.pmf a * r₁ a b) :=
            fun a => by ring
          simp_rw [this, ← Finset.mul_sum]; dsimp only [μ₁, expectDist]; ring
        have hlast : ∑ a : α, P.pmf a * (μ₁ b) ^ 2 = (μ₁ b) ^ 2 := by
          rw [← Finset.sum_mul, P.sum_one, one_mul]
        rw [hmid, hlast]; ring
      have h2 : expectDist P (fun a => (r₁ a b) ^ 2) ≤ τ * μ₁ b := by
        change ∑ a : α, P.pmf a * (r₁ a b) ^ 2 ≤ τ * ∑ a : α, P.pmf a * r₁ a b
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ => ?_
        have hsq : (r₁ a b) ^ 2 ≤ τ * r₁ a b := by nlinarith [hr1_nn a b, hr1_le a b]
        have := mul_le_mul_of_nonneg_left hsq (P.nonneg a)
        linarith
      nlinarith [sq_nonneg (μ₁ b)]
    exact hcs.trans (Real.sqrt_le_sqrt (by rw [hvar_eq]; exact div_le_div_of_nonneg_right hvar_le hN_pos.le))
  -- Combine the two integrals
  have hterm1 : ∑ b : β, ν.pmf b * Real.sqrt (τ * μ₁ b / (N : ℝ)) ≤ Real.sqrt (τ / (N : ℝ)) := by
    have hsum_mu1 : ∑ b : β, ν.pmf b * μ₁ b ≤ 1 := by
      calc ∑ b : β, ν.pmf b * μ₁ b
          ≤ ∑ b : β, ν.pmf b * 1 := Finset.sum_le_sum fun b _ =>
            mul_le_mul_of_nonneg_left (hμ1_le1 b) (ν.nonneg b)
        _ = 1 := by simp [ν.sum_one]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun b : β => Real.sqrt (ν.pmf b))
      (fun b : β => Real.sqrt (ν.pmf b * μ₁ b))
    have hL : ∑ b : β, Real.sqrt (ν.pmf b) * Real.sqrt (ν.pmf b * μ₁ b) =
        ∑ b : β, ν.pmf b * Real.sqrt (μ₁ b) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Real.sqrt_mul (ν.nonneg b), ← mul_assoc, Real.mul_self_sqrt (ν.nonneg b)]
    have hR1 : ∑ b : β, (Real.sqrt (ν.pmf b)) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (ν.nonneg _)]; exact ν.sum_one
    have hR2 : ∑ b : β, (Real.sqrt (ν.pmf b * μ₁ b)) ^ 2 = ∑ b : β, ν.pmf b * μ₁ b :=
      Finset.sum_congr rfl fun b _ => Real.sq_sqrt (mul_nonneg (ν.nonneg b) (hμ1_nn b))
    rw [hL, hR1, hR2, one_mul] at hcs
    have hsum_sqrt : ∑ b : β, ν.pmf b * Real.sqrt (μ₁ b) ≤ 1 := by
      have hsq : (∑ b : β, ν.pmf b * Real.sqrt (μ₁ b)) ^ 2 ≤ 1 := hcs.trans hsum_mu1
      have hnn : 0 ≤ ∑ b : β, ν.pmf b * Real.sqrt (μ₁ b) :=
        Finset.sum_nonneg fun b _ => mul_nonneg (ν.nonneg b) (Real.sqrt_nonneg _)
      nlinarith
    calc ∑ b : β, ν.pmf b * Real.sqrt (τ * μ₁ b / (N : ℝ))
        = Real.sqrt (τ / (N : ℝ)) * ∑ b : β, ν.pmf b * Real.sqrt (μ₁ b) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
          rw [show τ * μ₁ b / (N : ℝ) = (τ / (N : ℝ)) * μ₁ b by ring,
              Real.sqrt_mul (div_nonneg hτ.le hN_pos.le)]; ring
      _ ≤ Real.sqrt (τ / (N : ℝ)) * 1 := mul_le_mul_of_nonneg_left hsum_sqrt (Real.sqrt_nonneg _)
      _ = Real.sqrt (τ / (N : ℝ)) := mul_one _
  have hterm2 : ∑ b : β, ν.pmf b * (μ₂ b + (1 - μ₁ b)) =
      2 * ∑ p : α × β, if likelihoodRatio P W p.1 p.2 > τ then (jointOfChannel P W).pmf p else 0 := by
    have h1 : ∀ b : β, ν.pmf b * (μ₂ b + (1 - μ₁ b)) = 2 * (ν.pmf b * μ₂ b) := fun b => by
      by_cases hb : 0 < ν.pmf b
      · have hs := hμ_sum b hb; nlinarith
      · have hb0 : ν.pmf b = 0 := le_antisymm (not_lt.mp hb) (ν.nonneg b); simp [hb0]
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only [μ₂, expectDist, r₂]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hb : 0 < ν.pmf b
    · have hne : ν.pmf b ≠ 0 := ne_of_gt hb
      split_ifs with hgt
      · change ν.pmf b * (P.pmf a * (if ν.pmf b = 0 then 0 else (W a).pmf b / ν.pmf b)) =
          P.pmf a * (W a).pmf b
        rw [if_neg hne]; field_simp [hne]
      · simp
    · have hb0 : ν.pmf b = 0 := le_antisymm (not_lt.mp hb) (ν.nonneg b)
      have hr0 : r a b = 0 := by
        change (if ν.pmf b = 0 then 0 else (W a).pmf b / ν.pmf b) = 0
        rw [hb0, if_pos rfl]
      rw [hb0, zero_mul]
      change 0 = if r a b > τ then (jointOfChannel P W).pmf (a, b) else 0
      rw [hr0, if_neg (not_lt.mpr hτ.le)]
  have htot : 2 * expectDist (iidDist P N) (fun c => tvDistance (codebookMixture hN W c) ν) ≤
      Real.sqrt (τ / (N : ℝ)) +
      2 * ∑ p : α × β, if likelihoodRatio P W p.1 p.2 > τ then (jointOfChannel P W).pmf p else 0 := by
    calc 2 * expectDist (iidDist P N) (fun c => tvDistance (codebookMixture hN W c) ν)
        ≤ ∑ b : β, ν.pmf b * (Real.sqrt (τ * μ₁ b / (N : ℝ)) + (μ₂ b + (1 - μ₁ b))) := by
          refine hexp_le.trans (Finset.sum_le_sum fun b _ => ?_)
          apply mul_le_mul_of_nonneg_left _ (ν.nonneg b)
          rw [hexp_F2 b]; linarith [hexp_F1_var b]
      _ = ∑ b : β, ν.pmf b * Real.sqrt (τ * μ₁ b / (N : ℝ)) +
            ∑ b : β, ν.pmf b * (μ₂ b + (1 - μ₁ b)) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
      _ ≤ Real.sqrt (τ / (N : ℝ)) +
            2 * ∑ p : α × β, if likelihoodRatio P W p.1 p.2 > τ then (jointOfChannel P W).pmf p else 0 := by
          linarith [hterm1, hterm2]
  linarith

/-! ### 3. Lemma 4 (`lem:kl-sc`, Unified Jensen KL Soft-Covering Bound) -/

set_option maxHeartbeats 800000 in
/-- **Lemma 4 (`lem:kl-sc`, finite-alphabet base inequality):**
`E_{c ~ P^{⊗N}}[D(F_c ‖ ν)] ≤ E_{(U, T)}[log₂(1 + r(U, T) / N)]`. -/
theorem kl_soft_covering_finite {N : ℕ} (hN : 0 < N) (P : ProbDist α) (W : Channel α β) :
    expectDist (iidDist P N) (fun c => klDivergence (codebookMixture hN W c) (outputMarginal P W)) ≤
      expectDist (jointOfChannel P W) (fun p => log2 (1 + likelihoodRatio P W p.1 p.2 / (N : ℝ))) := by
  set ν := outputMarginal P W
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hln2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- Exchange sums: `E_c[D(F_c ‖ ν)] = (1/N) ∑_j ∑_b ν(b) E_c[r(c_j, b) log₂( (1/N) ∑_k r(c_k, b) )]`
  have hsym : expectDist (iidDist P N) (fun c => klDivergence (codebookMixture hN W c) ν) =
      ∑ b : β, ∑ a : α, (jointOfChannel P W).pmf (a, b) *
        expectDist (iidDist P N) (fun c =>
          log2 (likelihoodRatio P W a b / (N : ℝ) +
            (1 / (N : ℝ)) * ∑ k : Fin N, if k = ⟨0, hN⟩ then 0 else likelihoodRatio P W (c k) b)) := by
    let j0 : Fin N := ⟨0, hN⟩
    have hlog_swap : ∀ j : Fin N, ∀ a : α, ∀ b : β,
        expectDist (iidDist P N) (fun c =>
          log2 (likelihoodRatio P W a b / (N : ℝ) +
            (1 / (N : ℝ)) * ∑ k : Fin N, if k = j then 0 else likelihoodRatio P W (c k) b)) =
        expectDist (iidDist P N) (fun c =>
          log2 (likelihoodRatio P W a b / (N : ℝ) +
            (1 / (N : ℝ)) * ∑ k : Fin N, if k = j0 then 0 else likelihoodRatio P W (c k) b)) := by
      intro j a b
      let σ : Equiv.Perm (Fin N) := Equiv.swap j j0
      unfold expectDist
      let e : (Fin N → α) ≃ (Fin N → α) := Equiv.arrowCongr σ (Equiv.refl α)
      refine (Fintype.sum_equiv e _ _ fun c => ?_).symm
      have hpmf : (iidDist P N).pmf (e c) = (iidDist P N).pmf c := by
        change (∏ k : Fin N, P.pmf (c (σ.symm k))) = ∏ k : Fin N, P.pmf (c k)
        exact Fintype.prod_equiv σ.symm _ _ fun _ => rfl
      rw [hpmf]; congr 1
      change log2 (likelihoodRatio P W a b / (N : ℝ) +
          (1 / (N : ℝ)) * ∑ k : Fin N, if k = j0 then 0 else likelihoodRatio P W (c k) b) =
        log2 (likelihoodRatio P W a b / (N : ℝ) +
          (1 / (N : ℝ)) * ∑ k : Fin N, if k = j then 0 else likelihoodRatio P W (c (σ.symm k)) b)
      congr 3
      refine (Fintype.sum_equiv σ.symm (fun k => if k = j then 0 else likelihoodRatio P W (c (σ.symm k)) b)
        (fun k => if k = j0 then 0 else likelihoodRatio P W (c k) b) fun k => ?_).symm
      have : k = j ↔ σ.symm k = j0 := by
        constructor
        · rintro rfl; simp [σ]
        · intro h; rw [← σ.apply_symm_apply k, h]; simp [σ]
      by_cases hk : k = j
      · simp [hk, σ]
      · simp [hk, mt this.mpr hk]
    -- Expand KL and use symmetry over `j`
    simp_rw [klDivergence_eq_sum]
    unfold expectDist codebookMixture
    have hexp : ∀ c : Fin N → α, 0 < (iidDist P N).pmf c →
        ∑ b : β, ((1 / (N : ℝ)) * ∑ j : Fin N, (W (c j)).pmf b) *
          log2 (((1 / (N : ℝ)) * ∑ k : Fin N, (W (c k)).pmf b) / ν.pmf b) =
        (1 / (N : ℝ)) * ∑ j : Fin N, ∑ b : β, (W (c j)).pmf b *
          log2 (likelihoodRatio P W (c j) b / (N : ℝ) +
            (1 / (N : ℝ)) * ∑ k : Fin N, if k = j then 0 else likelihoodRatio P W (c k) b) := by
      intro c hc
      rw [Finset.mul_sum]
      rw [show (∑ j : Fin N, 1 / (N : ℝ) * ∑ b : β, (W (c j)).pmf b *
          log2 (likelihoodRatio P W (c j) b / (N : ℝ) +
            (1 / (N : ℝ)) * ∑ k : Fin N, if k = j then 0 else likelihoodRatio P W (c k) b)) =
        ∑ b : β, ∑ j : Fin N, 1 / (N : ℝ) * ((W (c j)).pmf b *
          log2 (likelihoodRatio P W (c j) b / (N : ℝ) +
            (1 / (N : ℝ)) * ∑ k : Fin N, if k = j then 0 else likelihoodRatio P W (c k) b)) by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hcj_pos : ∀ j : Fin N, 0 < P.pmf (c j) := fun j => by
        by_contra hnp
        have h0 : P.pmf (c j) = 0 := le_antisymm (not_lt.mp hnp) (P.nonneg _)
        have : (iidDist P N).pmf c = 0 := Finset.prod_eq_zero (Finset.mem_univ j) h0
        linarith
      by_cases hb : 0 < ν.pmf b
      · rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsplit : ((1 / (N : ℝ)) * ∑ k : Fin N, (W (c k)).pmf b) / ν.pmf b =
            likelihoodRatio P W (c j) b / (N : ℝ) +
            (1 / (N : ℝ)) * ∑ k : Fin N, if k = j then 0 else likelihoodRatio P W (c k) b := by
          have hsum_s : ∑ k : Fin N, likelihoodRatio P W (c k) b =
              likelihoodRatio P W (c j) b + ∑ k : Fin N, if k = j then 0 else likelihoodRatio P W (c k) b := by
            have := Finset.add_sum_erase Finset.univ (fun k => likelihoodRatio P W (c k) b) (Finset.mem_univ j)
            rw [← this]; congr 1
            rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
            simp only [ite_true, add_zero]
            exact Finset.sum_congr rfl fun k hk => by simp [Finset.ne_of_mem_erase hk]
          rw [mul_div_assoc, Finset.sum_div]
          have hlr_eq : ∑ k : Fin N, (W (c k)).pmf b / ν.pmf b = ∑ k : Fin N, likelihoodRatio P W (c k) b :=
            Finset.sum_congr rfl fun k _ => by
              change (W (c k)).pmf b / ν.pmf b = if ν.pmf b = 0 then 0 else (W (c k)).pmf b / ν.pmf b
              rw [ite_eq_right (ne_of_gt hb)]
          rw [hlr_eq, hsum_s]; ring
        simp_rw [← Finset.mul_sum]
        rw [hsplit]; ring
      · have hb0 : ν.pmf b = 0 := le_antisymm (not_lt.mp hb) (ν.nonneg b)
        have hW0 : ∀ j : Fin N, (W (c j)).pmf b = 0 := fun j =>
          absCont_channel_outputMarginal P W (hcj_pos j) b hb0
        simp [hW0]
    calc ∑ c : Fin N → α, (iidDist P N).pmf c *
            ∑ b : β, ((1 / (N : ℝ)) * ∑ j : Fin N, (W (c j)).pmf b) *
              log2 (((1 / (N : ℝ)) * ∑ k : Fin N, (W (c k)).pmf b) / ν.pmf b)
        = ∑ c : Fin N → α, (iidDist P N).pmf c *
            ((1 / (N : ℝ)) * ∑ j : Fin N, ∑ b : β, (W (c j)).pmf b *
              log2 (likelihoodRatio P W (c j) b / (N : ℝ) +
                (1 / (N : ℝ)) * ∑ k : Fin N, if k = j then 0 else likelihoodRatio P W (c k) b)) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          by_cases hc : 0 < (iidDist P N).pmf c
          · rw [hexp c hc]
          · have h0 : (iidDist P N).pmf c = 0 := le_antisymm (not_lt.mp hc) ((iidDist P N).nonneg c)
            simp [h0]
      _ = (1 / (N : ℝ)) * ∑ j : Fin N, ∑ b : β, ∑ a : α, (jointOfChannel P W).pmf (a, b) *
            ∑ c : Fin N → α, (iidDist P N).pmf c *
              log2 (likelihoodRatio P W a b / (N : ℝ) +
                (1 / (N : ℝ)) * ∑ k : Fin N, if k = j then 0 else likelihoodRatio P W (c k) b) := by
          simp_rw [← mul_assoc, mul_comm ((iidDist P N).pmf _) (1 / (N : ℝ)), mul_assoc,
            ← Finset.mul_sum]
          congr 1
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          -- Condition on `c j = a`: the remaining coordinates are independent!
          have hcond : ∀ a : α, ∑ c : Fin N → α, (if c j = a then (iidDist P N).pmf c *
                log2 (likelihoodRatio P W a b / (N : ℝ) +
                  (1 / (N : ℝ)) * ∑ k : Fin N, if k = j then 0 else likelihoodRatio P W (c k) b) else 0) =
              P.pmf a * ∑ c : Fin N → α, (iidDist P N).pmf c *
                log2 (likelihoodRatio P W a b / (N : ℝ) +
                  (1 / (N : ℝ)) * ∑ k : Fin N, if k = j then 0 else likelihoodRatio P W (c k) b) := by
            intro a
            let G : (Fin N → α) → ℝ := fun c =>
              log2 (likelihoodRatio P W a b / (N : ℝ) +
                (1 / (N : ℝ)) * ∑ k : Fin N, if k = j then 0 else likelihoodRatio P W (c k) b)
            have hG_indep : ∀ c : Fin N → α, ∀ x : α, G (Function.update c j x) = G c := by
              intro c x; dsimp only [G]; congr 3
              refine Finset.sum_congr rfl fun k _ => ?_
              by_cases hk : k = j <;> simp [hk]
            have hprod_upd : ∀ c : Fin N → α, ∀ x : α,
                (iidDist P N).pmf (Function.update c j x) * P.pmf (c j) =
                (iidDist P N).pmf c * P.pmf x := by
              intro c x
              change (∏ k : Fin N, P.pmf (Function.update c j x k)) * P.pmf (c j) =
                (∏ k : Fin N, P.pmf (c k)) * P.pmf x
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
                  ← Finset.mul_prod_erase Finset.univ (fun k => P.pmf (c k)) (Finset.mem_univ j)]
              have heq : ∏ k ∈ Finset.univ.erase j, P.pmf (Function.update c j x k) =
                  ∏ k ∈ Finset.univ.erase j, P.pmf (c k) :=
                Finset.prod_congr rfl fun k hk => by simp [Finset.ne_of_mem_erase hk]
              rw [Function.update_self, heq]; ring
            -- Sum over `x : α` of `P.pmf x * (LHS)` = `P.pmf a * (RHS)`
            have hmul_eq : ∀ x : α,
                P.pmf x * (∑ c : Fin N → α, if c j = a then (iidDist P N).pmf c * G c else 0) =
                P.pmf a * (∑ c : Fin N → α, if c j = x then (iidDist P N).pmf c * G c else 0) := by
              intro x
              let f : (Fin N → α) → (Fin N → α) := fun c => Function.update c j x
              have hL_f : (∑ c : Fin N → α, if c j = a then P.pmf x * ((iidDist P N).pmf c * G c) else 0) =
                  ∑ c ∈ Finset.univ.filter (fun c : Fin N → α => c j = a), P.pmf x * ((iidDist P N).pmf c * G c) := by
                rw [Finset.sum_filter]
              have hR_f : (∑ c : Fin N → α, if c j = x then P.pmf a * ((iidDist P N).pmf c * G c) else 0) =
                  ∑ c ∈ Finset.univ.filter (fun c : Fin N → α => c j = x), P.pmf a * ((iidDist P N).pmf c * G c) := by
                rw [Finset.sum_filter]
              rw [Finset.mul_sum, Finset.mul_sum]
              simp_rw [mul_ite, mul_zero]
              rw [hL_f, hR_f]
              refine Finset.sum_bij (fun c _ => Function.update c j x) ?_ ?_ ?_ ?_
              · intro c _; simp
              · intro c₁ hc₁ c₂ hc₂ heq
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
                ext k
                by_cases hk : k = j
                · rw [hk, hc₁, hc₂]
                · have := congrFun heq k; simpa [hk] using this
              · intro d hd
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
                refine ⟨Function.update d j a, by simp, ?_⟩
                ext k; by_cases hk : k = j <;> simp [hk, hd]
              · intro c hc
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
                rw [hG_indep c x]
                have hup := hprod_upd c x
                rw [hc] at hup
                calc P.pmf x * ((iidDist P N).pmf c * G c)
                    = ((iidDist P N).pmf c * P.pmf x) * G c := by ring
                  _ = ((iidDist P N).pmf (Function.update c j x) * P.pmf a) * G c := by rw [← hup]
                  _ = P.pmf a * ((iidDist P N).pmf (Function.update c j x) * G c) := by ring
            have hsum_x := congrArg (Finset.sum Finset.univ) (funext hmul_eq)
            simp_rw [← Finset.sum_mul, P.sum_one, one_mul, ← Finset.mul_sum] at hsum_x
            rw [hsum_x]
            congr 1
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun c _ => by simp [G]
          have h1 : ∀ c : Fin N → α,
              (iidDist P N).pmf c * ((W (c j)).pmf b *
                log2 (likelihoodRatio P W (c j) b / (N : ℝ) +
                  (1 / (N : ℝ)) * ∑ k : Fin N, if k = j then 0 else likelihoodRatio P W (c k) b)) =
              ∑ a : α, (W a).pmf b * (if c j = a then (iidDist P N).pmf c *
                log2 (likelihoodRatio P W a b / (N : ℝ) +
                  (1 / (N : ℝ)) * ∑ k : Fin N, if k = j then 0 else likelihoodRatio P W (c k) b) else 0) := by
            intro c
            have : ∀ a : α, (W a).pmf b * (if c j = a then (iidDist P N).pmf c *
                log2 (likelihoodRatio P W a b / (N : ℝ) +
                  (1 / (N : ℝ)) * ∑ k : Fin N, if k = j then 0 else likelihoodRatio P W (c k) b) else 0) =
                if a = c j then (iidDist P N).pmf c * ((W (c j)).pmf b *
                  log2 (likelihoodRatio P W (c j) b / (N : ℝ) +
                    (1 / (N : ℝ)) * ∑ k : Fin N, if k = j then 0 else likelihoodRatio P W (c k) b)) else 0 := by
              intro a; by_cases h : a = c j <;> simp [h, eq_comm] <;> ring
            simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          simp_rw [← Finset.mul_sum]
          calc ∑ c : Fin N → α, (iidDist P N).pmf c * ((W (c j)).pmf b *
                  log2 (likelihoodRatio P W (c j) b / (N : ℝ) +
                    (1 / (N : ℝ)) * ∑ k : Fin N, if k = j then 0 else likelihoodRatio P W (c k) b))
              = ∑ c : Fin N → α, ∑ a : α, (W a).pmf b * (if c j = a then (iidDist P N).pmf c *
                  log2 (likelihoodRatio P W a b / (N : ℝ) +
                    (1 / (N : ℝ)) * ∑ k : Fin N, if k = j then 0 else likelihoodRatio P W (c k) b) else 0) :=
                Finset.sum_congr rfl fun c _ => h1 c
            _ = ∑ a : α, (W a).pmf b * ∑ c : Fin N → α, if c j = a then (iidDist P N).pmf c *
                  log2 (likelihoodRatio P W a b / (N : ℝ) +
                    (1 / (N : ℝ)) * ∑ k : Fin N, if k = j then 0 else likelihoodRatio P W (c k) b) else 0 := by
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
            _ = _ := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [hcond a]; dsimp only [jointOfChannel]; ring
      _ = ∑ b : β, ∑ a : α, (jointOfChannel P W).pmf (a, b) *
            ∑ c : Fin N → α, (iidDist P N).pmf c *
              log2 (likelihoodRatio P W a b / (N : ℝ) +
                (1 / (N : ℝ)) * ∑ k : Fin N, if k = j0 then 0 else likelihoodRatio P W (c k) b) := by
          have hconst : ∀ j : Fin N,
              ∑ b : β, ∑ a : α, (jointOfChannel P W).pmf (a, b) *
                ∑ c : Fin N → α, (iidDist P N).pmf c *
                  log2 (likelihoodRatio P W a b / (N : ℝ) +
                    (1 / (N : ℝ)) * ∑ k : Fin N, if k = j then 0 else likelihoodRatio P W (c k) b) =
              ∑ b : β, ∑ a : α, (jointOfChannel P W).pmf (a, b) *
                ∑ c : Fin N → α, (iidDist P N).pmf c *
                  log2 (likelihoodRatio P W a b / (N : ℝ) +
                    (1 / (N : ℝ)) * ∑ k : Fin N, if k = j0 then 0 else likelihoodRatio P W (c k) b) :=
            fun j => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by
              congr 1; exact hlog_swap j a b
          simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  -- Apply Jensen to concave `log₂` on `(0, ∞)`
  rw [hsym]
  have hconc : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) log2 := by
    refine ⟨convex_Ioi 0, fun x hx y hy s t hs ht hst => ?_⟩
    have hlog_conc : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) Real.log := by
      refine strictConcaveOn_of_deriv2_neg (convex_Ioi 0) ?_ ?_ |>.concaveOn
      · exact Real.continuousOn_log.mono (fun u hu => ne_of_gt hu)
      · intro u hu
        simp only [interior_Ioi, Set.mem_Ioi] at hu
        have h1 : deriv Real.log =ᶠ[nhds u] fun z => z⁻¹ :=
          Filter.eventually_of_mem (Ioi_mem_nhds hu) fun z _ => Real.deriv_log z
        change deriv (deriv Real.log) u < 0
        rw [h1.deriv_eq, deriv_inv]
        exact neg_neg_of_pos (inv_pos.mpr (sq_pos_of_pos hu))
    have h := hlog_conc.2 hx hy hs ht hst
    simp only [smul_eq_mul, log2] at h ⊢
    calc s * (Real.log x / Real.log 2) + t * (Real.log y / Real.log 2)
        = (s * Real.log x + t * Real.log y) / Real.log 2 := by ring
      _ ≤ Real.log (s * x + t * y) / Real.log 2 := div_le_div_of_nonneg_right h hln2_pos.le
  calc ∑ b : β, ∑ a : α, (jointOfChannel P W).pmf (a, b) *
          expectDist (iidDist P N) (fun c =>
            log2 (likelihoodRatio P W a b / (N : ℝ) +
              (1 / (N : ℝ)) * ∑ k : Fin N, if k = ⟨0, hN⟩ then 0 else likelihoodRatio P W (c k) b))
      ≤ ∑ b : β, ∑ a : α, (jointOfChannel P W).pmf (a, b) *
          log2 (1 + likelihoodRatio P W a b / (N : ℝ)) := by
        refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun a _ => ?_
        by_cases hpos : 0 < (jointOfChannel P W).pmf (a, b)
        · apply mul_le_mul_of_nonneg_left _ hpos.le
          have hPa : 0 < P.pmf a :=
            pos_of_mul_pos_left hpos ((W a).nonneg b)
          have hWb : 0 < (W a).pmf b :=
            pos_of_mul_pos_right hpos (P.nonneg a)
          have hνb : 0 < ν.pmf b :=
            lt_of_lt_of_le hpos (Finset.single_le_sum (fun x _ => (jointOfChannel P W).nonneg (x, b))
              (Finset.mem_univ a))
          have hr_pos : 0 < likelihoodRatio P W a b := by
            change 0 < if ν.pmf b = 0 then 0 else (W a).pmf b / ν.pmf b
            rw [if_neg (ne_of_gt hνb)]; exact div_pos hWb hνb
          let X : (Fin N → α) → ℝ := fun c =>
            likelihoodRatio P W a b / (N : ℝ) +
            (1 / (N : ℝ)) * ∑ k : Fin N, if k = ⟨0, hN⟩ then 0 else likelihoodRatio P W (c k) b
          have hX_pos : ∀ c : Fin N → α, 0 < X c := fun c => by
            apply add_pos_of_pos_of_nonneg (div_pos hr_pos hN_pos)
            apply mul_nonneg (by positivity)
            exact Finset.sum_nonneg fun k _ => by
              split_ifs
              · exact le_rfl
              · change 0 ≤ if ν.pmf b = 0 then 0 else (W (c k)).pmf b / ν.pmf b
                rw [if_neg (ne_of_gt hνb)]
                exact div_nonneg ((W _).nonneg _) hνb.le
          have hj := hconc.le_map_sum (t := Finset.univ) (w := (iidDist P N).pmf) (p := X)
            (fun c _ => (iidDist P N).nonneg c) (iidDist P N).sum_one (fun c _ => hX_pos c)
          simp only [smul_eq_mul] at hj
          have hmean : ∑ c : Fin N → α, (iidDist P N).pmf c * X c =
              likelihoodRatio P W a b / (N : ℝ) + ((N : ℝ) - 1) / (N : ℝ) := by
            dsimp only [X]
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (iidDist P N).sum_one,
              one_mul]
            congr 1
            simp_rw [← mul_assoc, mul_comm ((iidDist P N).pmf _) (1 / (N : ℝ)), mul_assoc,
              ← Finset.mul_sum, Finset.mul_sum]
            rw [Finset.sum_comm]
            have hsum_k : ∑ k : Fin N, ∑ c : Fin N → α, (iidDist P N).pmf c *
                (if k = ⟨0, hN⟩ then 0 else likelihoodRatio P W (c k) b) = (N : ℝ) - 1 := by
              have : ∀ k : Fin N, ∑ c : Fin N → α, (iidDist P N).pmf c *
                  (if k = ⟨0, hN⟩ then 0 else likelihoodRatio P W (c k) b) =
                  if k = ⟨0, hN⟩ then 0 else 1 := by
                intro k; split_ifs with hk
                · simp
                · exact (expectDist_codebook_eval P (fun x => likelihoodRatio P W x b) k).trans
                    (expectDist_likelihoodRatio P W hνb)
              simp_rw [this]
              rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨0, hN⟩ : Fin N))]
              simp only [ite_true, add_zero]
              have hrest : ∑ k ∈ Finset.univ.erase (⟨0, hN⟩ : Fin N), (if k = ⟨0, hN⟩ then (0 : ℝ) else 1) =
                  ((Finset.univ.erase (⟨0, hN⟩ : Fin N)).card : ℝ) := by
                trans ∑ _k ∈ Finset.univ.erase (⟨0, hN⟩ : Fin N), (1 : ℝ)
                · exact Finset.sum_congr rfl fun k hk => by simp [Finset.ne_of_mem_erase hk]
                · simp
              rw [hrest, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
              rw [Nat.cast_sub hN, Nat.cast_one]
            calc ∑ k : Fin N, ∑ c : Fin N → α, (1 / (N : ℝ)) * ((iidDist P N).pmf c *
                    (if k = ⟨0, hN⟩ then 0 else likelihoodRatio P W (c k) b))
                = (1 / (N : ℝ)) * ∑ k : Fin N, ∑ c : Fin N → α, (iidDist P N).pmf c *
                    (if k = ⟨0, hN⟩ then 0 else likelihoodRatio P W (c k) b) := by
                    simp_rw [← Finset.mul_sum]
              _ = (1 / (N : ℝ)) * ((N : ℝ) - 1) := by rw [hsum_k]
              _ = ((N : ℝ) - 1) / (N : ℝ) := by ring
          refine hj.trans ?_
          rw [hmean]
          unfold log2
          apply div_le_div_of_nonneg_right _ hln2_pos.le
          have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
          have hterm_nn : 0 ≤ ((N : ℝ) - 1) / (N : ℝ) := div_nonneg (by linarith) hN_pos.le
          apply Real.log_le_log (add_pos_of_pos_of_nonneg (div_pos hr_pos hN_pos) hterm_nn)
          have : ((N : ℝ) - 1) / (N : ℝ) ≤ 1 := by rw [div_le_one hN_pos]; linarith
          linarith
        · have h0 : (jointOfChannel P W).pmf (a, b) = 0 :=
            le_antisymm (not_lt.mp hpos) ((jointOfChannel P W).nonneg (a, b))
          simp [h0]
    _ = expectDist (jointOfChannel P W) (fun p => log2 (1 + likelihoodRatio P W p.1 p.2 / (N : ℝ))) := by
        unfold expectDist; rw [Fintype.sum_prod_type, Finset.sum_comm]

/-- Elementary inequality `0 ≤ log₂(1 + 2^a) ≤ max a 0 + 1` used in Lemma 4(i). -/
lemma log2_one_add_rpow_bounds (a : ℝ) :
    0 ≤ log2 (1 + (2 : ℝ) ^ a) ∧ log2 (1 + (2 : ℝ) ^ a) ≤ max a 0 + 1 := by
  have hln2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpow_pos : 0 < (2 : ℝ) ^ a := Real.rpow_pos_of_pos (by norm_num) a
  constructor
  · unfold log2; exact div_nonneg (Real.log_nonneg (by linarith)) hln2_pos.le
  · have hle : 1 + (2 : ℝ) ^ a ≤ (2 : ℝ) ^ (max a 0 + 1) := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (max a 0) :=
        Real.one_le_rpow (by norm_num) (le_max_right a 0)
      have h2 : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ (max a 0) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_max_left a 0)
      have h3 : (2 : ℝ) ^ (max a 0 + 1) = (2 : ℝ) ^ (max a 0) * 2 := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one]
      linarith
    unfold log2
    rw [div_le_iff₀ hln2_pos]
    calc Real.log (1 + (2 : ℝ) ^ a)
        ≤ Real.log ((2 : ℝ) ^ (max a 0 + 1)) := Real.log_le_log (by positivity) hle
      _ = (max a 0 + 1) * Real.log 2 := Real.log_rpow (by norm_num) _

/-! ### 4. Likelihood-Encoder TV Identity & Entropy Continuity under TV -/

/-- For any two joint distributions `Π, Q` sharing the same conditional kernel `W` from `α` to `β`,
`TV(Π, Q) = TV(Π_fst, Q_fst)`. -/
theorem tvDistance_shared_channel (P₁ P₂ : ProbDist α) (W : Channel α β) :
    tvDistance (jointOfChannel P₁ W) (jointOfChannel P₂ W) = tvDistance P₁ P₂ := by
  unfold tvDistance
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  calc ∑ b : β, |P₁.pmf a * (W a).pmf b - P₂.pmf a * (W a).pmf b|
      = ∑ b : β, |P₁.pmf a - P₂.pmf a| * (W a).pmf b :=
        Finset.sum_congr rfl fun b _ => by
          rw [← sub_mul, abs_mul, abs_of_nonneg ((W a).nonneg b)]
    _ = |P₁.pmf a - P₂.pmf a| * ∑ b : β, (W a).pmf b := (Finset.mul_sum _ _ _).symm
    _ = |P₁.pmf a - P₂.pmf a| := by rw [(W a).sum_one, mul_one]

/-- Maximal coupling of two finite probability distributions `P, Q : ProbDist α`, achieving
`P_coupling(X ≠ Y) = TV(P, Q)`. -/
noncomputable def maxCoupling (P Q : ProbDist α) : ProbDist (α × α) := by
  classical
  let τ := tvDistance P Q
  exact if hτ : τ = 0 then
    { pmf := fun p => if p.1 = p.2 then P.pmf p.1 else 0
      nonneg := fun p => by split_ifs <;> [exact P.nonneg p.1; exact le_rfl]
      sum_one := by
        rw [Fintype.sum_prod_type]
        simp_rw [Finset.sum_ite_eq, Finset.mem_univ, if_true]
        exact P.sum_one }
  else
    let m : α → ℝ := fun a => min (P.pmf a) (Q.pmf a)
    let p_ex : α → ℝ := fun a => max (P.pmf a - Q.pmf a) 0
    let q_ex : α → ℝ := fun a => max (Q.pmf a - P.pmf a) 0
    { pmf := fun p => (if p.1 = p.2 then m p.1 else 0) + (p_ex p.1 * q_ex p.2) / τ
      nonneg := fun p => add_nonneg
        (by split_ifs <;> [exact le_min (P.nonneg p.1) (Q.nonneg p.1); exact le_rfl])
        (div_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _))
          (by
            have hnn : 0 ≤ τ := mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ => abs_nonneg _)
            exact hnn))
      sum_one := by
        have hsum_pe : ∑ a : α, p_ex a = τ := by
          have h1 : ∀ a : α, p_ex a - q_ex a = P.pmf a - Q.pmf a := fun a => by
            dsimp only [p_ex, q_ex]; rcases le_total (P.pmf a) (Q.pmf a) with h | h <;>
              simp [max_eq_right, max_eq_left, sub_nonpos.mpr h, sub_nonneg.mpr h]
          have h2 : ∀ a : α, p_ex a + q_ex a = |P.pmf a - Q.pmf a| := fun a => by
            dsimp only [p_ex, q_ex]; rcases le_total (P.pmf a) (Q.pmf a) with h | h <;>
              simp [max_eq_right, max_eq_left, abs_of_nonpos, abs_of_nonneg,
                    sub_nonpos.mpr h, sub_nonneg.mpr h]
          have hsub : ∑ a : α, p_ex a - ∑ a : α, q_ex a = 0 := by
            rw [← Finset.sum_sub_distrib]; simp_rw [h1, Finset.sum_sub_distrib, P.sum_one, Q.sum_one, sub_self]
          have hadd : ∑ a : α, p_ex a + ∑ a : α, q_ex a = 2 * τ := by
            rw [← Finset.sum_add_distrib]; simp_rw [h2]; dsimp only [τ, tvDistance]; ring
          linarith
        have hsum_qe : ∑ a : α, q_ex a = τ := by
          have h1 : ∀ a : α, p_ex a - q_ex a = P.pmf a - Q.pmf a := fun a => by
            dsimp only [p_ex, q_ex]; rcases le_total (P.pmf a) (Q.pmf a) with h | h <;>
              simp [max_eq_right, max_eq_left, sub_nonpos.mpr h, sub_nonneg.mpr h]
          have hsub : ∑ a : α, p_ex a - ∑ a : α, q_ex a = 0 := by
            rw [← Finset.sum_sub_distrib]; simp_rw [h1, Finset.sum_sub_distrib, P.sum_one, Q.sum_one, sub_self]
          linarith
        have hsum_m : ∑ a : α, m a = 1 - τ := by
          have h1 : ∀ a : α, m a + p_ex a = P.pmf a := fun a => by
            dsimp only [m, p_ex]; rcases le_total (P.pmf a) (Q.pmf a) with h | h <;>
              simp [min_eq_left, min_eq_right, max_eq_right, max_eq_left, sub_nonpos.mpr h,
                    sub_nonneg.mpr h, h]
          have := congrArg (Finset.sum Finset.univ) (funext h1)
          simp_rw [Finset.sum_add_distrib] at this
          linarith [P.sum_one, hsum_pe]
        rw [Fintype.sum_prod_type]
        calc ∑ a : α, ∑ b : α, ((if a = b then m a else 0) + p_ex a * q_ex b / τ)
            = ∑ a : α, (m a + p_ex a * (∑ b : α, q_ex b) / τ) :=
              Finset.sum_congr rfl fun a _ => by
                rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ a),
                    ← Finset.sum_div, ← Finset.mul_sum]
          _ = ∑ a : α, m a + ∑ a : α, p_ex a := by
              rw [hsum_qe, Finset.sum_add_distrib]
              congr 1; exact Finset.sum_congr rfl fun a _ => mul_div_cancel_right₀ _ hτ
          _ = 1 := by linarith [hsum_m, hsum_pe] }

private lemma maxCoupling_pmf_of_zero (P Q : ProbDist α) (h : tvDistance P Q = 0) (p : α × α) :
    (maxCoupling P Q).pmf p = if p.1 = p.2 then P.pmf p.1 else 0 := by
  unfold maxCoupling; rw [dif_pos h]

private lemma maxCoupling_pmf_of_ne (P Q : ProbDist α) (h : tvDistance P Q ≠ 0) (p : α × α) :
    (maxCoupling P Q).pmf p =
      (if p.1 = p.2 then min (P.pmf p.1) (Q.pmf p.1) else 0) +
      max (P.pmf p.1 - Q.pmf p.1) 0 * max (Q.pmf p.2 - P.pmf p.2) 0 / tvDistance P Q := by
  unfold maxCoupling; rw [dif_neg h]

/-- **Entropy continuity under TV (Fannes / maximal-coupling bound):**
For any `P, Q : ProbDist α` with `2 ≤ |α|` and `τ := TV(P, Q) ≤ 1/2`,
`|H(P) - H(Q)| ≤ τ · log₂(|α| - 1) + h₂(τ)` (and in particular `≤ τ · log₂|α| + h₂(τ)`). -/
theorem abs_shannonEntropy_sub_le_tv (P Q : ProbDist α) (hcard : 2 ≤ Fintype.card α) :
    |shannonEntropy P - shannonEntropy Q| ≤
      tvDistance P Q * log2 (Fintype.card α : ℝ) + binaryEntropy (tvDistance P Q) := by
  classical
  set τ := tvDistance P Q
  have hτ_nn : 0 ≤ τ := mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ => abs_nonneg _)
  have hτ_le1 : τ ≤ 1 := by
    have h1 : ∑ a : α, |P.pmf a - Q.pmf a| ≤ ∑ a : α, (P.pmf a + Q.pmf a) :=
      Finset.sum_le_sum fun a _ => by
        calc |P.pmf a - Q.pmf a| ≤ |P.pmf a| + |Q.pmf a| := abs_sub _ _
          _ = P.pmf a + Q.pmf a := by rw [abs_of_nonneg (P.nonneg a), abs_of_nonneg (Q.nonneg a)]
    rw [Finset.sum_add_distrib, P.sum_one, Q.sum_one] at h1
    change (1 / 2 : ℝ) * ∑ a : α, |P.pmf a - Q.pmf a| ≤ 1
    linarith
  have h_one_side : ∀ (A B : ProbDist α), tvDistance A B = τ →
      shannonEntropy A - shannonEntropy B ≤ τ * log2 (Fintype.card α : ℝ) + binaryEntropy τ := by
    intro A B hAB
    let C := maxCoupling A B
    have hC_fst : C.fst = A := by
      apply probDist_ext; intro a; unfold ProbDist.fst
      by_cases h0 : tvDistance A B = 0
      · simp_rw [show ∀ b, C.pmf (a, b) = if a = b then A.pmf a else 0 from
          fun b => maxCoupling_pmf_of_zero A B h0 (a, b)]
        simp
      · have hsum_qe : ∑ b : α, max (B.pmf b - A.pmf b) 0 = tvDistance A B := by
          have h1 : ∀ x : α, max (A.pmf x - B.pmf x) 0 - max (B.pmf x - A.pmf x) 0 = A.pmf x - B.pmf x := fun x => by
            rcases le_total (A.pmf x) (B.pmf x) with h | h <;> simp [sub_nonpos.mpr h, sub_nonneg.mpr h]
          have h2 : ∀ x : α, max (A.pmf x - B.pmf x) 0 + max (B.pmf x - A.pmf x) 0 = |A.pmf x - B.pmf x| := fun x => by
            rcases le_total (A.pmf x) (B.pmf x) with h | h <;> simp [abs_of_nonpos, abs_of_nonneg, sub_nonpos.mpr h, sub_nonneg.mpr h]
          have hsub : ∑ x, max (A.pmf x - B.pmf x) 0 - ∑ x, max (B.pmf x - A.pmf x) 0 = 0 := by
            rw [← Finset.sum_sub_distrib]; simp_rw [h1, Finset.sum_sub_distrib, A.sum_one, B.sum_one, sub_self]
          have hadd : ∑ x, max (A.pmf x - B.pmf x) 0 + ∑ x, max (B.pmf x - A.pmf x) 0 = 2 * tvDistance A B := by
            rw [← Finset.sum_add_distrib]; simp_rw [h2]; unfold tvDistance; ring
          linarith
        simp_rw [show ∀ b, C.pmf (a, b) =
            (if a = b then min (A.pmf a) (B.pmf a) else 0) +
            max (A.pmf a - B.pmf a) 0 * max (B.pmf b - A.pmf b) 0 / tvDistance A B from
          fun b => maxCoupling_pmf_of_ne A B h0 (a, b)]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ a),
            ← Finset.sum_div, ← Finset.mul_sum, hsum_qe, mul_div_cancel_right₀ _ h0]
        rcases le_total (A.pmf a) (B.pmf a) with h | h <;>
          simp [sub_nonpos.mpr h, sub_nonneg.mpr h, h]
    have hC_snd : C.snd = B := by
      apply probDist_ext; intro b; unfold ProbDist.snd
      by_cases h0 : tvDistance A B = 0
      · have hs : ∑ x : α, |A.pmf x - B.pmf x| = 0 := by
          have : (1 / 2 : ℝ) * ∑ x : α, |A.pmf x - B.pmf x| = 0 := h0
          linarith
        have hb0 := le_antisymm
          ((Finset.single_le_sum (fun x _ => abs_nonneg (A.pmf x - B.pmf x)) (Finset.mem_univ b)).trans hs.le)
          (abs_nonneg _)
        simp_rw [show ∀ a, C.pmf (a, b) = if a = b then A.pmf a else 0 from
          fun a => maxCoupling_pmf_of_zero A B h0 (a, b)]
        simp [sub_eq_zero.mp (abs_eq_zero.mp hb0)]
      · have hsum_pe : ∑ a : α, max (A.pmf a - B.pmf a) 0 = tvDistance A B := by
          have h1 : ∀ x : α, max (A.pmf x - B.pmf x) 0 - max (B.pmf x - A.pmf x) 0 = A.pmf x - B.pmf x := fun x => by
            rcases le_total (A.pmf x) (B.pmf x) with h | h <;> simp [sub_nonpos.mpr h, sub_nonneg.mpr h]
          have h2 : ∀ x : α, max (A.pmf x - B.pmf x) 0 + max (B.pmf x - A.pmf x) 0 = |A.pmf x - B.pmf x| := fun x => by
            rcases le_total (A.pmf x) (B.pmf x) with h | h <;> simp [abs_of_nonpos, abs_of_nonneg, sub_nonpos.mpr h, sub_nonneg.mpr h]
          have hsub : ∑ x, max (A.pmf x - B.pmf x) 0 - ∑ x, max (B.pmf x - A.pmf x) 0 = 0 := by
            rw [← Finset.sum_sub_distrib]; simp_rw [h1, Finset.sum_sub_distrib, A.sum_one, B.sum_one, sub_self]
          have hadd : ∑ x, max (A.pmf x - B.pmf x) 0 + ∑ x, max (B.pmf x - A.pmf x) 0 = 2 * tvDistance A B := by
            rw [← Finset.sum_add_distrib]; simp_rw [h2]; unfold tvDistance; ring
          linarith
        simp_rw [show ∀ a, C.pmf (a, b) =
            (if a = b then min (A.pmf a) (B.pmf a) else 0) +
            max (A.pmf a - B.pmf a) 0 * max (B.pmf b - A.pmf b) 0 / tvDistance A B from
          fun a => maxCoupling_pmf_of_ne A B h0 (a, b)]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ b),
            ← Finset.sum_div, ← Finset.sum_mul, hsum_pe, mul_div_cancel_left₀ _ h0]
        rcases le_total (A.pmf b) (B.pmf b) with h | h <;>
          simp [sub_nonpos.mpr h, sub_nonneg.mpr h, h]
    have hpe : estErrorProb C id = τ := by
      unfold estErrorProb
      by_cases h0 : tvDistance A B = 0
      · simp_rw [show ∀ p, C.pmf p = if p.1 = p.2 then A.pmf p.1 else 0 from
          maxCoupling_pmf_of_zero A B h0]
        rw [← hAB, h0]
        exact Finset.sum_eq_zero fun p _ => by
          by_cases h1 : p.1 = p.2 <;> simp [h1, Ne.symm]
      · simp_rw [show ∀ p, C.pmf p =
            (if p.1 = p.2 then min (A.pmf p.1) (B.pmf p.1) else 0) +
            max (A.pmf p.1 - B.pmf p.1) 0 * max (B.pmf p.2 - A.pmf p.2) 0 / tvDistance A B from
          maxCoupling_pmf_of_ne A B h0]
        have h1 : ∀ a : α, max (A.pmf a - B.pmf a) 0 * max (B.pmf a - A.pmf a) 0 = 0 := fun a => by
          rcases le_total (A.pmf a) (B.pmf a) with h | h <;> simp [sub_nonpos.mpr h]
        have hsum_pe : ∑ a : α, max (A.pmf a - B.pmf a) 0 = tvDistance A B := by
          have h1' : ∀ x : α, max (A.pmf x - B.pmf x) 0 - max (B.pmf x - A.pmf x) 0 = A.pmf x - B.pmf x := fun x => by
            rcases le_total (A.pmf x) (B.pmf x) with h | h <;> simp [sub_nonpos.mpr h, sub_nonneg.mpr h]
          have h2' : ∀ x : α, max (A.pmf x - B.pmf x) 0 + max (B.pmf x - A.pmf x) 0 = |A.pmf x - B.pmf x| := fun x => by
            rcases le_total (A.pmf x) (B.pmf x) with h | h <;> simp [abs_of_nonpos, abs_of_nonneg, sub_nonpos.mpr h, sub_nonneg.mpr h]
          have hsub : ∑ x, max (A.pmf x - B.pmf x) 0 - ∑ x, max (B.pmf x - A.pmf x) 0 = 0 := by
            rw [← Finset.sum_sub_distrib]; simp_rw [h1', Finset.sum_sub_distrib, A.sum_one, B.sum_one, sub_self]
          have hadd : ∑ x, max (A.pmf x - B.pmf x) 0 + ∑ x, max (B.pmf x - A.pmf x) 0 = 2 * tvDistance A B := by
            rw [← Finset.sum_add_distrib]; simp_rw [h2']; unfold tvDistance; ring
          linarith
        have hsum_qe : ∑ a : α, max (B.pmf a - A.pmf a) 0 = tvDistance A B := by
          have h1' : ∀ x : α, max (A.pmf x - B.pmf x) 0 - max (B.pmf x - A.pmf x) 0 = A.pmf x - B.pmf x := fun x => by
            rcases le_total (A.pmf x) (B.pmf x) with h | h <;> simp [sub_nonpos.mpr h, sub_nonneg.mpr h]
          have hsub : ∑ x, max (A.pmf x - B.pmf x) 0 - ∑ x, max (B.pmf x - A.pmf x) 0 = 0 := by
            rw [← Finset.sum_sub_distrib]; simp_rw [h1', Finset.sum_sub_distrib, A.sum_one, B.sum_one, sub_self]
          linarith
        have htot : ∑ p : α × α, (if id p.2 ≠ p.1 then
            (if p.1 = p.2 then min (A.pmf p.1) (B.pmf p.1) else 0) +
              max (A.pmf p.1 - B.pmf p.1) 0 * max (B.pmf p.2 - A.pmf p.2) 0 / tvDistance A B
            else 0) =
            ∑ p : α × α, max (A.pmf p.1 - B.pmf p.1) 0 * max (B.pmf p.2 - A.pmf p.2) 0 / tvDistance A B := by
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases h : p.1 = p.2
          · simp [h, h1 p.2]
          · simp [h, Ne.symm h]
        rw [htot, Fintype.sum_prod_type]
        calc ∑ a : α, ∑ b : α, max (A.pmf a - B.pmf a) 0 * max (B.pmf b - A.pmf b) 0 / tvDistance A B
            = ∑ a : α, max (A.pmf a - B.pmf a) 0 := Finset.sum_congr rfl fun a _ => by
                rw [← Finset.sum_div, ← Finset.mul_sum, hsum_qe, mul_div_cancel_right₀ _ h0]
          _ = τ := by rw [hsum_pe, hAB]
    have hfano := fano_inequality C id hcard
    rw [hpe] at hfano
    have hdiff_le : shannonEntropy A - shannonEntropy B ≤ condEntropy C := by
      have hch := shannonEntropy_chain_rule C
      have hsub := shannonEntropy_subadd C
      rw [hC_snd] at hch
      rw [hC_fst, hC_snd] at hsub
      -- Wait: `H(A) ≤ H(A, B) = H(B) + H(A | B)`, i.e. `H(A) - H(B) ≤ H(A | B)`!
      have hle : shannonEntropy A ≤ shannonEntropy C := by
        rw [← hC_fst]
        have h1 : shannonEntropy C = shannonEntropy C.fst + condEntropy (C.map Prod.swap) := by
          have := shannonEntropy_chain_rule (C.map Prod.swap)
          rw [shannonEntropy_swap, snd_map_swap] at this; exact this
        rw [h1]; linarith [condEntropy_nonneg (C.map Prod.swap)]
      linarith
    have hlog_mono : log2 ((Fintype.card α : ℝ) - 1) ≤ log2 (Fintype.card α : ℝ) := by
      unfold log2
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (by
          have : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hcard
          linarith) (by linarith))
        (Real.log_pos one_lt_two).le
    have := mul_le_mul_of_nonneg_left hlog_mono hτ_nn
    linarith
  have htv_symm : tvDistance Q P = τ := by
    unfold tvDistance; congr 1; exact Finset.sum_congr rfl fun a _ => abs_sub_comm _ _
  exact abs_le.mpr ⟨by linarith [h_one_side Q P htv_symm], h_one_side P Q rfl⟩

end DiscreteAux

end InfoTheory.PaperProofs.RdpLimitedCommonRandomness

