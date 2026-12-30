import InfoTheory.PaperProofs.RandomInsertionIidSuboptimalitySupport.Coupling2
import InfoTheory.PaperProofs.RandomInsertionIidSuboptimalitySupport.Averages

/-! # Lemma 3 and the reduction of `b_m - a_m` to the no-meeting probability. -/

noncomputable section
open scoped Classical
open Finset Real

namespace InfoTheory.PaperProofs.RandomInsertionIidSuboptimality

variable {p : ℝ} {m : ℕ}

/-- Unnormalized no-meeting mass of the product posterior on the class `ys`. -/
def NM (p : ℝ) (k : ℕ) (x : Fin m → Bool) (ys : List Bool) : ℝ :=
  ∑ ω : (Fin m → Option Bool) × (Fin m → Option Bool),
    if meets k ω.1 ω.2 then 0 else cls p x ys ω.1 * cls p x ys ω.2

/-- Normalizer of the class `ys`. -/
def Zc (p : ℝ) (x : Fin m → Bool) (ys : List Bool) : ℝ := ∑ h, cls p x ys h

/-- `ν(x, ys)`: the posterior probability that two independent histories do not meet. -/
def nu (p : ℝ) (k : ℕ) (x : Fin m → Bool) (ys : List Bool) : ℝ := NM p k x ys / Zc p x ys ^ 2

theorem NM_nonneg (hp : 0 < p) (hp1 : p < 1) (k : ℕ) (x : Fin m → Bool) (ys : List Bool) :
    0 ≤ NM p k x ys :=
  sum_nonneg fun ω _ => by
    split_ifs; exact le_rfl
    exact mul_nonneg (cls_nonneg hp hp1 x ys _) (cls_nonneg hp hp1 x ys _)

theorem nu_nonneg (hp : 0 < p) (hp1 : p < 1) (k : ℕ) (x : Fin m → Bool) (ys : List Bool) :
    0 ≤ nu p k x ys := div_nonneg (NM_nonneg hp hp1 k x ys) (sq_nonneg _)

/-- Conditional mutual information `I(A₁; T | Y_{1:m} = ys, X = x)` in nats. -/
def condMI (p : ℝ) (x : Fin m → Bool) (ys : List Bool) : ℝ :=
  (cent (cls p x ys) A1 (fun _ => ()) - cent (cls p x ys) A1 (tailV x)) / Zc p x ys

/-- **Lemma 3** (tail-swap coupling), in nats: `I(A₁; T | ys, x) ≤ h̄(ν(x, ys))`
for every `k ≥ 1` with `2k ≤ m` (the paper takes `k = ⌊m/2⌋`). -/
theorem lemma3 (hp : 0 < p) (hp1 : p < 1) {k : ℕ} (hk : 2 * k ≤ m) (hk1 : 1 ≤ k)
    (x : Fin m → Bool) (ys : List Bool) (hZ : 0 < Zc p x ys) :
    condMI p x ys ≤ hbar (nu p k x ys) := by
  have hc := cls_nonneg hp hp1 x ys
  unfold condMI
  rw [div_le_iff₀ hZ, cent_bool hc, cent_bool hc, ← sum_sub_distrib]
  have step : ∀ h, cls p x ys h * Real.binEntropy (post (cls p x ys) A1 (fun _ => ()) h) -
      cls p x ys h * Real.binEntropy (post (cls p x ys) A1 (tailV x) h) ≤
      cls p x ys h * hbar |post (cls p x ys) A1 (tailV x) h - post (cls p x ys) A1 (fun _ => ()) h| := by
    intro h
    rw [← mul_sub, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (binEntropy_sub_le_hbar (post_nonneg hc _ _ h)
      (post_le_one hc _ _ h) (post_nonneg hc _ _ h) (post_le_one hc _ _ h)) (hc h)
  refine (sum_le_sum fun h _ => step h).trans ?_
  have hb := hbar_jensen_le univ (cls p x ys)
    (fun h => |post (cls p x ys) A1 (tailV x) h - post (cls p x ys) A1 (fun _ => ()) h|) hc
    (fun h => abs_nonneg _) (B := nu p k x ys) ?_
  · rw [mul_comm]; exact hb
  · have := coupling_bound hp hp1 hk hk1 x ys
    change _ ≤ NM p k x ys / Zc p x ys at this
    refine this.trans (le_of_eq ?_)
    unfold nu; change NM p k x ys / Zc p x ys = NM p k x ys / Zc p x ys ^ 2 * Zc p x ys
    field_simp

/-- The pointwise no-meeting probability `ν(x, Y_{1:m}(x, h))` with `k = ⌊m/2⌋`. -/
def nuH (p : ℝ) (x : Fin m → Bool) (h : Fin m → Option Bool) : ℝ :=
  nu p (m / 2) x ((out x h).take m)

theorem mass_take_eq (x : Fin m → Bool) (h : Fin m → Option Bool) :
    mass (hw p) (fun h => (out x h).take m) h = Zc p x ((out x h).take m) := by
  unfold mass Zc cls
  refine sum_congr rfl fun h' _ => ?_
  by_cases t : (out x h').take m = (out x h).take m <;> simp [t]

theorem post_take_eq (x : Fin m → Bool) (h : Fin m → Option Bool) :
    post (hw p) A1 (fun h => (out x h).take m) h =
      post (cls p x ((out x h).take m)) A1 (fun _ => ()) h := by
  unfold post
  rw [mass_take_eq]
  have hm : mass (cls p x ((out x h).take m)) (fun _ => ()) h = Zc p x ((out x h).take m) := by
    unfold mass Zc; simp
  rw [hm]
  congr 1
  refine sum_congr rfl fun h' _ => ?_
  unfold cls
  by_cases a : A1 h' = true <;> by_cases t : (out x h').take m = (out x h).take m <;> simp [a, t]

theorem post_out_eq (x : Fin m → Bool) (h : Fin m → Option Bool) :
    post (hw p) A1 (out x) h = post (cls p x ((out x h).take m)) A1 (tailV x) h := by
  have key : ∀ h', out x h' = out x h ↔
      ((out x h').take m = (out x h).take m ∧ tailV x h' = tailV x h) := by
    intro h'
    constructor
    · intro e; exact ⟨by rw [e], by unfold tailV; rw [e]⟩
    · rintro ⟨e1, e2⟩
      rw [← List.take_append_drop m (out x h'), ← List.take_append_drop m (out x h), e1]
      unfold tailV at e2; rw [e2]
  unfold post mass
  congr 1
  · refine sum_congr rfl fun h' _ => ?_
    unfold cls
    by_cases a : A1 h' = true <;> by_cases t1 : (out x h').take m = (out x h).take m <;>
      by_cases t2 : tailV x h' = tailV x h <;> simp [a, t1, t2, key]
  · refine sum_congr rfl fun h' _ => ?_
    unfold cls
    by_cases t1 : (out x h').take m = (out x h).take m <;>
      by_cases t2 : tailV x h' = tailV x h <;> simp [t1, t2, key]

/-- `f_m(x) - g_m(x) ≤ h̄(E[ν | x])` (nats), for `m ≥ 2`. -/
theorem ff_sub_gg_le (hp : 0 < p) (hp1 : p < 1) (hm : 2 ≤ m) (x : Fin m → Bool) :
    ff p x - gg p x ≤ hbar (∑ h, hw p h * nuH p x h) := by
  have hμ := hw_nonneg (n := m) hp hp1
  have hk : 2 * (m / 2) ≤ m := Nat.mul_div_le m 2
  have hk1 : 1 ≤ m / 2 := by omega
  unfold ff gg
  rw [cent_bool hμ, cent_bool hμ, ← sum_sub_distrib]
  set D : (Fin m → Option Bool) → ℝ := fun h =>
    |post (cls p x ((out x h).take m)) A1 (tailV x) h -
      post (cls p x ((out x h).take m)) A1 (fun _ => ()) h|
  have step : ∀ h, hw p h * Real.binEntropy (post (hw p) A1 (fun h => (out x h).take m) h) -
      hw p h * Real.binEntropy (post (hw p) A1 (out x) h) ≤ hw p h * hbar (D h) := by
    intro h
    rw [← mul_sub, post_take_eq, post_out_eq]
    have hc := cls_nonneg hp hp1 x ((out x h).take m)
    refine mul_le_mul_of_nonneg_left ?_ (hμ h)
    have := binEntropy_sub_le_hbar (post_nonneg hc A1 (fun _ => ()) h) (post_le_one hc _ _ h)
      (post_nonneg hc A1 (tailV x) h) (post_le_one hc _ _ h)
    rwa [abs_sub_comm] at this
  refine (sum_le_sum fun h _ => step h).trans ?_
  have hb := hbar_jensen_le univ (hw p) D hμ (fun h => abs_nonneg _)
    (B := ∑ h, hw p h * nuH p x h) ?_
  · rwa [sum_hw, one_mul] at hb
  rw [sum_hw, mul_one, sum_tower hμ (fun h => (out x h).take m)]
  refine sum_le_sum fun h _ => mul_le_mul_of_nonneg_left ?_ (hμ h)
  beta_reduce
  set ys := (out x h).take m
  have hin : ∀ h' : Fin m → Option Bool,
      (if (out x h').take m = ys then hw p h' * D h' else 0) =
      cls p x ys h' * |post (cls p x ys) A1 (tailV x) h' - post (cls p x ys) A1 (fun _ => ()) h'| := by
    intro h'
    by_cases t : (out x h').take m = ys
    · have hc : cls p x ys h' = hw p h' := by unfold cls; rw [if_pos t]
      rw [if_pos t, hc]; simp only [D]; rw [t]
    · have hc : cls p x ys h' = 0 := by unfold cls; rw [if_neg t]
      rw [if_neg t, hc, zero_mul]
  calc _ = (∑ h', cls p x ys h' *
        |post (cls p x ys) A1 (tailV x) h' - post (cls p x ys) A1 (fun _ => ()) h'|) / Zc p x ys := by
        rw [mass_take_eq]
        congr 1
        refine sum_congr rfl fun h' _ => ?_
        rw [← hin h']
        by_cases t : (out x h').take m = ys <;> simp [t]
    _ ≤ nuH p x h := by
      rcases (sum_nonneg fun h' (_ : h' ∈ univ) => cls_nonneg hp hp1 x ys h').lt_or_eq with hZ | hZ
      · rw [div_le_iff₀ (show 0 < Zc p x ys from hZ)]
        refine (coupling_bound hp hp1 hk hk1 x ys).trans (le_of_eq ?_)
        unfold nuH nu NM Zc; change _ = _ / (∑ h, cls p x ys h) ^ 2 * _
        field_simp
        rfl
      · have : ∀ h', cls p x ys h' = 0 := fun h' =>
          le_antisymm ((single_le_sum (fun h _ => cls_nonneg hp hp1 x ys h) (mem_univ h')).trans
            hZ.symm.le) (cls_nonneg hp hp1 x ys h')
        simp only [this, zero_mul, sum_const_zero]
        rw [zero_div]; exact nu_nonneg hp hp1 _ x ys

/-- The average no-meeting probability `E_U ν(X, ys)`. -/
def Enu (p : ℝ) (m : ℕ) : ℝ := (∑ x : Fin m → Bool, ∑ h, hw p h * nuH p x h) / 2 ^ m

theorem Enu_nonneg (hp : 0 < p) (hp1 : p < 1) (m : ℕ) : 0 ≤ Enu p m :=
  div_nonneg (sum_nonneg fun x _ => sum_nonneg fun h _ =>
    mul_nonneg (hw_nonneg hp hp1 h) (nu_nonneg hp hp1 _ x _)) (by positivity)

/-- `b_m - a_m ≤ h̄(E_U ν)` for `m ≥ 2`. -/
theorem bb_sub_aa_le (hp : 0 < p) (hp1 : p < 1) (hm : 2 ≤ m) :
    bb p m - aa p m ≤ hbar (Enu p m) := by
  unfold bb aa
  rw [← sub_div, ← sum_sub_distrib, div_le_iff₀ (by positivity)]
  refine (sum_le_sum fun x _ => ff_sub_gg_le hp hp1 hm x).trans ?_
  have := hbar_jensen_le (univ : Finset (Fin m → Bool)) (fun _ => (1 : ℝ))
    (fun x => ∑ h, hw p h * nuH p x h)
    (fun _ => zero_le_one) (fun x => sum_nonneg fun h _ =>
      mul_nonneg (hw_nonneg hp hp1 h) (nu_nonneg hp hp1 _ x _)) (B := Enu p m) ?_
  · simp only [one_mul, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at this
    push_cast at this
    linarith
  · simp only [one_mul, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; unfold Enu; rw [div_mul_cancel₀ _ (by positivity)]

end InfoTheory.PaperProofs.RandomInsertionIidSuboptimality
