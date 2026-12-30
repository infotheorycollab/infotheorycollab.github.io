import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Cell
import InfoTheory.Bridge.Coding

/-!
# Finite divergence toolkit (nats) for the n-letter argument

Laws are raw nonnegative functions `S → ℝ` summing to one; `Hn` is entropy in nats and `klN`
(from `Cell.lean`) is divergence in nats.  Proved here:

* `klN_nonneg` (Gibbs), `jensen_gap` (`H(P) - Σ λ_t H(R_t) = Σ λ_t D(R_t‖P)` for `P = Σ λ_t R_t`);
* `klN_eq_klDivergence` and, through Mathlib's `klDiv`, data processing for maps and channels;
* `MI_eq_klN`, `MI_nonneg` for a law on a product;
* `sum_coord_klN_le` (divergence from the uniform law on `{±1}ⁿ` dominates the sum of the
  coordinate divergences) and `level_one_le` (`Σ_i (E x_i)² ≤ 2 D(μ‖unif)`), via binary Pinsker.
-/

namespace InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate

open Real InfoTheory InfoTheory.Bridge

section Basic

variable {S T : Type*} [Fintype S] [Fintype T]

/-- `P` is a probability law. -/
def IsLaw (P : S → ℝ) : Prop := (∀ s, 0 ≤ P s) ∧ ∑ s, P s = 1

/-- Entropy in nats. -/
noncomputable def Hn (P : S → ℝ) : ℝ := ∑ s, Real.negMulLog (P s)

/-- Pushforward of a (sub)law along a map. -/
noncomputable def push [DecidableEq T] (f : S → T) (Q : S → ℝ) (t : T) : ℝ :=
  ∑ s, if f s = t then Q s else 0

lemma sum_push [DecidableEq T] (f : S → T) (Q : S → ℝ) : ∑ t, push f Q t = ∑ s, Q s := by
  unfold push; rw [Finset.sum_comm]; simp

lemma push_nonneg [DecidableEq T] (f : S → T) (Q : S → ℝ) (hQ : ∀ s, 0 ≤ Q s) (t : T) :
    0 ≤ push f Q t :=
  Finset.sum_nonneg fun s _ => by split_ifs <;> simp [hQ s]

lemma push_isLaw [DecidableEq T] (f : S → T) (Q : S → ℝ) (hQ : IsLaw Q) : IsLaw (push f Q) :=
  ⟨push_nonneg f Q hQ.1, by rw [sum_push]; exact hQ.2⟩

/-- Expectations of functions of `f` can be computed under the pushforward. -/
lemma sum_mul_comp [DecidableEq T] (f : S → T) (Q : S → ℝ) (F : T → ℝ) :
    ∑ s, Q s * F (f s) = ∑ t, push f Q t * F t := by
  unfold push
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single (f s)]
  · simp
  · intro b _ hb; rw [if_neg (Ne.symm hb)]; ring
  · simp

lemma push_le_of_mem [DecidableEq T] (f : S → T) (Q : S → ℝ) (hQ : ∀ s, 0 ≤ Q s) (s : S) :
    Q s ≤ push f Q (f s) := by
  unfold push
  have := Finset.single_le_sum (f := fun s' => if f s' = f s then Q s' else 0)
    (fun s' _ => by split_ifs <;> simp [hQ s']) (Finset.mem_univ s)
  simpa using this

/-- Termwise Gibbs bound: `q - p ≤ q log(q/p)` when `p = 0 → q = 0`. -/
lemma term_ge (q p : ℝ) (hq : 0 ≤ q) (hp : 0 ≤ p) (hac : p = 0 → q = 0) :
    q - p ≤ q * Real.log (q / p) := by
  rcases eq_or_lt_of_le hq with h | h
  · subst h; simp; linarith
  · have hp' : 0 < p := by
      rcases eq_or_lt_of_le hp with h' | h'
      · exact absurd (hac h'.symm) h.ne'
      · exact h'
    have hl := Real.one_sub_inv_le_log_of_pos (div_pos h hp')
    rw [inv_div] at hl
    have : q * (1 - p / q) = q - p := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left hl h.le]

/-- **Gibbs' inequality** (nats). -/
lemma klN_nonneg (Q P : S → ℝ) (hQ : IsLaw Q) (hP : ∀ s, 0 ≤ P s) (hPs : ∑ s, P s ≤ 1)
    (hac : ∀ s, P s = 0 → Q s = 0) : 0 ≤ klN Q P := by
  unfold klN
  have h := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) =>
    term_ge (Q s) (P s) (hQ.1 s) (hP s) (hac s)
  rw [Finset.sum_sub_distrib, hQ.2] at h
  linarith

/-- **Jensen gap identity.** If `P = Σ_t λ_t R_t` with nonnegative data, then
`H(P) - Σ_t λ_t H(R_t) = Σ_t λ_t D(R_t ‖ P)`. -/
lemma jensen_gap {ι : Type*} [Fintype ι] (lam : ι → ℝ) (R : ι → S → ℝ) (P : S → ℝ)
    (hlam : ∀ t, 0 ≤ lam t) (hR : ∀ t s, 0 ≤ R t s) (hP : ∀ s, P s = ∑ t, lam t * R t s) :
    Hn P - ∑ t, lam t * Hn (R t) = ∑ t, lam t * klN (R t) P := by
  unfold Hn klN
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (f := fun t s => lam t * Real.negMulLog (R t s)),
    Finset.sum_comm (f := fun t s => lam t * (R t s * Real.log (R t s / P s))),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hterm : ∀ t, lam t * (R t s * Real.log (R t s / P s))
      = lam t * R t s * Real.log (R t s) - lam t * R t s * Real.log (P s) := by
    intro t
    rcases eq_or_lt_of_le (hlam t) with hl | hl
    · rw [← hl]; ring
    rcases eq_or_lt_of_le (hR t s) with hr | hr
    · rw [← hr]; ring
    have hPpos : 0 < P s := by
      rw [hP s]
      exact lt_of_lt_of_le (mul_pos hl hr)
        (Finset.single_le_sum (f := fun t => lam t * R t s)
          (fun t' _ => mul_nonneg (hlam t') (hR t' s)) (Finset.mem_univ t))
    rw [Real.log_div hr.ne' hPpos.ne']; ring
  simp_rw [hterm, Finset.sum_sub_distrib, Real.negMulLog]
  rw [← Finset.sum_mul, ← hP s]
  have : ∀ t, lam t * (-R t s * Real.log (R t s)) = -(lam t * R t s * Real.log (R t s)) := by
    intro t; ring
  simp_rw [this, Finset.sum_neg_distrib]
  ring

end Basic

section Bridge

variable {S T : Type*} [Fintype S] [Fintype T]

/-- Package a law as a Core `ProbDist`. -/
def toPD (P : S → ℝ) (hP : IsLaw P) : ProbDist S := ⟨P, hP.1, hP.2⟩

lemma klN_eq_klDivergence (Q P : ProbDist S) :
    klN Q.pmf P.pmf = Real.log 2 * klDivergence Q P := by
  unfold klN klDivergence
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs with h
  · have : Q.pmf s = 0 := le_antisymm h (Q.nonneg s)
    simp [this]
  · unfold log2
    have : Real.log 2 ≠ 0 := by positivity
    field_simp

lemma push_eq_map [DecidableEq T] (f : S → T) (P : ProbDist S) :
    push f P.pmf = (P.map f).pmf := by
  funext t; simp only [push, ProbDist.map]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> simp_all

/-- **Data processing (maps)** in nats. -/
lemma klN_push_le [DecidableEq T] (f : S → T) (Q P : S → ℝ) (hQ : IsLaw Q) (hP : IsLaw P)
    (hac : ∀ s, P s = 0 → Q s = 0) : klN (push f Q) (push f P) ≤ klN Q P := by
  have h := klDivergence_map_le f (toPD Q hQ) (toPD P hP) hac
  have e1 := klN_eq_klDivergence ((toPD Q hQ).map f) ((toPD P hP).map f)
  have e2 := klN_eq_klDivergence (toPD Q hQ) (toPD P hP)
  rw [← push_eq_map, ← push_eq_map] at e1
  simp only [toPD] at e1 e2 ⊢
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left h (Real.log_nonneg (by norm_num))

/-- Output law of a channel `Tk : S → T → ℝ`. -/
def chan (Tk : S → T → ℝ) (Q : S → ℝ) (t : T) : ℝ := ∑ s, Q s * Tk s t

/-- **Data processing (channels)** in nats. -/
lemma klN_chan_le (Tk : S → T → ℝ) (hT0 : ∀ s t, 0 ≤ Tk s t) (hT1 : ∀ s, ∑ t, Tk s t = 1)
    (Q P : S → ℝ) (hQ : IsLaw Q) (hP : IsLaw P) (hac : ∀ s, P s = 0 → Q s = 0) :
    klN (chan Tk Q) (chan Tk P) ≤ klN Q P := by
  let W : DMC S T := ⟨Tk, hT0, hT1⟩
  have h := klDivergence_channel_le W (toPD Q hQ) (toPD P hP) hac
  have e1 := klN_eq_klDivergence (W.joint (toPD Q hQ)).snd (W.joint (toPD P hP)).snd
  have e2 := klN_eq_klDivergence (toPD Q hQ) (toPD P hP)
  have hc : ∀ R (hR : IsLaw R), (W.joint (toPD R hR)).snd.pmf = chan Tk R := by
    intro R hR; funext t; simp [ProbDist.snd, DMC.joint, chan, toPD, W]
  rw [hc Q hQ, hc P hP] at e1
  simp only [toPD] at e2
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left h (Real.log_nonneg (by norm_num))

end Bridge

section MutualInfo

variable {α β : Type*} [Fintype α] [Fintype β]

/-- First marginal of a law on `α × β`. -/
def mA (R : α × β → ℝ) (a : α) : ℝ := ∑ b, R (a, b)
/-- Second marginal. -/
def mB (R : α × β → ℝ) (b : β) : ℝ := ∑ a, R (a, b)

/-- Mutual information (nats) of a law on a product. -/
noncomputable def MI (R : α × β → ℝ) : ℝ := Hn (mA R) + Hn (mB R) - Hn R

lemma mA_ge (R : α × β → ℝ) (hR : ∀ x, 0 ≤ R x) (x : α × β) : R x ≤ mA R x.1 := by
  unfold mA
  exact Finset.single_le_sum (f := fun b => R (x.1, b)) (fun b _ => hR _) (Finset.mem_univ x.2)

lemma mB_ge (R : α × β → ℝ) (hR : ∀ x, 0 ≤ R x) (x : α × β) : R x ≤ mB R x.2 := by
  unfold mB
  exact Finset.single_le_sum (f := fun a => R (a, x.2)) (fun a _ => hR _) (Finset.mem_univ x.1)

lemma sum_mA (R : α × β → ℝ) : ∑ a, mA R a = ∑ x, R x := by
  unfold mA; rw [Fintype.sum_prod_type]

lemma sum_mB (R : α × β → ℝ) : ∑ b, mB R b = ∑ x, R x := by
  unfold mB; rw [Finset.sum_comm, Fintype.sum_prod_type]

lemma MI_eq_klN (R : α × β → ℝ) (hR : ∀ x, 0 ≤ R x) :
    MI R = klN R (fun x => mA R x.1 * mB R x.2) := by
  unfold MI klN Hn
  have h1 : ∑ a, Real.negMulLog (mA R a) = ∑ x : α × β, -(R x * Real.log (mA R x.1)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Real.negMulLog, mA, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  have h2 : ∑ b, Real.negMulLog (mB R b) = ∑ x : α × β, -(R x * Real.log (mB R x.2)) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Real.negMulLog, mB, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [h1, h2, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases eq_or_lt_of_le (hR x) with h | h
  · rw [← h]; simp
  · have ha := lt_of_lt_of_le h (mA_ge R hR x)
    have hb := lt_of_lt_of_le h (mB_ge R hR x)
    rw [Real.log_div h.ne' (mul_pos ha hb).ne', Real.log_mul ha.ne' hb.ne']
    unfold Real.negMulLog; ring

lemma MI_nonneg (R : α × β → ℝ) (hR : IsLaw R) : 0 ≤ MI R := by
  rw [MI_eq_klN R hR.1]
  apply klN_nonneg R _ hR
  · intro x
    exact mul_nonneg (Finset.sum_nonneg fun b _ => hR.1 _) (Finset.sum_nonneg fun a _ => hR.1 _)
  · rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, sum_mA, sum_mB, hR.2]; norm_num
  · intro x hx
    rcases mul_eq_zero.mp hx with h | h
    · exact le_antisymm (h ▸ mA_ge R hR.1 x) (hR.1 x)
    · exact le_antisymm (h ▸ mB_ge R hR.1 x) (hR.1 x)

end MutualInfo

section Coordinates

variable {n : ℕ}

/-- Law of the `i`-th coordinate. -/
noncomputable def coordLaw (μ : (Fin n → Bool) → ℝ) (i : Fin n) : Bool → ℝ := push (fun x => x i) μ

/-- The uniform law on `{±1}ⁿ`. -/
noncomputable def unifN (n : ℕ) : (Fin n → Bool) → ℝ := fun _ => (1 / 2 : ℝ) ^ n

lemma klN_unif_split (μ : (Fin n → Bool) → ℝ) (hμ : IsLaw μ) :
    klN μ (unifN n) = klN μ (fun x => ∏ i, coordLaw μ i (x i))
      + ∑ i, klN (coordLaw μ i) (fun _ => 1 / 2) := by
  have hc : ∀ i x, μ x ≤ coordLaw μ i (x i) := fun i x =>
    push_le_of_mem (fun y : Fin n → Bool => y i) μ hμ.1 x
  have hc0 : ∀ i b, 0 ≤ coordLaw μ i b := fun i b => push_nonneg _ μ hμ.1 b
  -- the coordinate terms
  have hcoord : ∀ i, klN (coordLaw μ i) (fun _ => 1 / 2)
      = ∑ x, μ x * Real.log (coordLaw μ i (x i) / (1 / 2)) := by
    intro i
    unfold klN
    rw [sum_mul_comp (fun x => x i) μ (fun b => Real.log (coordLaw μ i b / (1 / 2)))]
    rfl
  simp_rw [hcoord]
  rw [Finset.sum_comm]
  unfold klN unifN
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum, ← mul_add]
  rcases eq_or_lt_of_le (hμ.1 x) with h | h
  · rw [← h]; simp
  · congr 1
    have hpos : ∀ i, 0 < coordLaw μ i (x i) := fun i => lt_of_lt_of_le h (hc i x)
    have hprod : 0 < ∏ i, coordLaw μ i (x i) := Finset.prod_pos fun i _ => hpos i
    rw [Real.log_div h.ne' hprod.ne', Real.log_div h.ne' (by positivity)]
    have : ∑ i, Real.log (coordLaw μ i (x i) / (1 / 2))
        = Real.log (∏ i, coordLaw μ i (x i)) - Real.log ((1 / 2 : ℝ) ^ n) := by
      rw [Real.log_prod (fun i _ => (hpos i).ne'), Real.log_pow]
      simp_rw [Real.log_div (hpos _).ne' (by norm_num : (1 / 2 : ℝ) ≠ 0)]
      rw [Finset.sum_sub_distrib]; simp
    rw [this]; ring

lemma sum_coord_klN_le (μ : (Fin n → Bool) → ℝ) (hμ : IsLaw μ) :
    ∑ i, klN (coordLaw μ i) (fun _ => 1 / 2) ≤ klN μ (unifN n) := by
  rw [klN_unif_split μ hμ]
  have hc0 : ∀ i b, 0 ≤ coordLaw μ i b := fun i b => push_nonneg _ μ hμ.1 b
  have : 0 ≤ klN μ (fun x => ∏ i, coordLaw μ i (x i)) := by
    apply klN_nonneg μ _ hμ
    · intro x; exact Finset.prod_nonneg fun i _ => hc0 i _
    · have : ∑ x : Fin n → Bool, ∏ i, coordLaw μ i (x i) = ∏ i, ∑ b, coordLaw μ i b := by
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
      have h1 : ∀ i, ∑ b, coordLaw μ i b = 1 := fun i => by
        unfold coordLaw; rw [sum_push]; exact hμ.2
      rw [this, Finset.prod_congr rfl (fun i _ => h1 i), Finset.prod_const_one]
    · intro x hx
      obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hx
      exact le_antisymm (hi ▸ push_le_of_mem (fun y : Fin n → Bool => y i) μ hμ.1 x) (hμ.1 x)
  linarith

/-- **Binary Pinsker** (nats): `(ν(+) - ν(-))² ≤ 2 D(ν ‖ unif)` for a law `ν` on `Bool`. -/
lemma binary_pinsker (ν : Bool → ℝ) (hν : IsLaw ν) :
    (ν false - ν true) ^ 2 ≤ 2 * klN ν (fun _ => 1 / 2) := by
  let U : ProbDist Bool := ⟨fun _ => 1 / 2, fun _ => by norm_num, by simp⟩
  have hp := pinsker_inequality (toPD ν hν) U (fun a h => by simp [U] at h)
  have e := klN_eq_klDivergence (toPD ν hν) U
  simp only [toPD, U] at e hp
  rw [e]
  unfold tvDistance at hp
  simp only [Fintype.sum_bool] at hp
  have hs := hν.2
  simp only [Fintype.sum_bool] at hs
  have h1 : ν true - 1 / 2 = -(ν false - 1 / 2) := by linarith
  rw [h1, abs_neg] at hp
  have hsq := sq_abs (ν false - 1 / 2)
  have : (ν false - ν true) ^ 2 = 4 * (ν false - 1 / 2) ^ 2 := by
    have : ν false - ν true = 2 * (ν false - 1 / 2) := by linarith
    rw [this]; ring
  rw [this]
  have : 2 * (1 / 2 * (|ν false - 1 / 2| + |ν false - 1 / 2|)) ^ 2
      = 2 * (ν false - 1 / 2) ^ 2 := by rw [← hsq]; ring
  linarith

/-- **Level-one inequality.** `Σ_i (E_μ x_i)² ≤ 2 D(μ ‖ unif)` with signs `x_i = sg(x i)`. -/
theorem level_one_le (μ : (Fin n → Bool) → ℝ) (hμ : IsLaw μ) :
    ∑ i, (∑ x, μ x * sg (x i)) ^ 2 ≤ 2 * klN μ (unifN n) := by
  have hmean : ∀ i, ∑ x, μ x * sg (x i) = coordLaw μ i false - coordLaw μ i true := by
    intro i
    rw [sum_mul_comp (fun x => x i) μ sg]
    simp [sg, coordLaw]; ring
  simp_rw [hmean]
  calc ∑ i, (coordLaw μ i false - coordLaw μ i true) ^ 2
      ≤ ∑ i, 2 * klN (coordLaw μ i) (fun _ => 1 / 2) :=
        Finset.sum_le_sum fun i _ => binary_pinsker _ (push_isLaw _ μ hμ)
    _ = 2 * ∑ i, klN (coordLaw μ i) (fun _ => 1 / 2) := by rw [Finset.mul_sum]
    _ ≤ 2 * klN μ (unifN n) := by linarith [sum_coord_klN_le μ hμ]

end Coordinates

end InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate
