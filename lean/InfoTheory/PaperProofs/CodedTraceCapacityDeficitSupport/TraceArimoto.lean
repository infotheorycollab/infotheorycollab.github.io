import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Arimoto
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Operational

namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit
open InfoTheory.Bridge InfoTheory.Solutions.DnaStorageUnorderedChannel

variable (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) (T : ℕ)
include hq hq'

theorem trace_reference_product {m n : ℕ} {α A B : ℝ}
    (hF : HasReference (traceDMC q hq hq' T m) α A)
    (hG : HasReference (traceDMC q hq hq' T n) α B) :
    HasReference (traceDMC q hq hq' T (m+n)) α (A * B) := by
  classical
  refine reference_product hF hG (fun x i => x (Fin.castAdd n i))
    (fun x i => x (Fin.natAdd m i)) (fun a b i => appendTrace (a i, b i)) ?_
  intro x g
  let e := Equiv.arrowProdEquivProdArrow (Fin T) (fun _ => Trace m) (fun _ => Trace n)
  change (∑ y, (∏ i, deletionProb q (List.ofFn x) (traceList (y i))) * g y) = _
  simp_rw [← taggedRow_pushforward q (n := m) (m := n) (fun _ : Fin T => x)]
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [Finset.mul_sum]
  rw [← Fintype.sum_prod_type' (fun a b => (traceDMC q hq hq' T m).trans
    (fun i => x (Fin.castAdd n i)) a *
    ((traceDMC q hq hq' T n).trans (fun i => x (Fin.natAdd m i)) b *
      g (fun i => appendTrace (a i,b i))))]
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro z _
  rw [taggedRow, Finset.prod_mul_distrib, mul_assoc]
  rfl

theorem trace_reference_blocks {m : ℕ} {α D : ℝ} (ha : 1 < α)
    (hF : HasReference (traceDMC q hq hq' T m) α (2 ^ ((α-1)*D))) (k r : ℕ) :
    HasReference (traceDMC q hq hq' T (k*m+r)) α
      (2 ^ ((α-1) * ((k:ℝ)*D + r))) := by
  induction k with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_add, Nat.cast_zero, zero_mul, zero_add]
    have hh := reference_reveal (traceDMC q hq hq' T r) ha
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
      ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), mul_comm (r:ℝ)] at hh
    exact hh
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm (k*m) m, Nat.add_assoc, Nat.cast_succ]
    rw [show (α-1)*(((k:ℝ)+1)*D+r) = (α-1)*D + (α-1)*(k*D+r) by ring,
      Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact trace_reference_product q hq hq' T hF ih

omit hq hq' in
theorem arimoto_scalar {α N P R D : ℝ} {n m k r : ℕ}
    (ha : 1 < α) (hN : 0 < N) (hR : (n:ℝ)*R ≤ log2 N) (hD : 0 ≤ D)
    (hm : 0 < m) (hr : r < m) (hn : k*m+r = n)
    (h : (N*P) ^ α ≤ N * (2:ℝ) ^ ((α-1) * ((k:ℝ)*D+r))) :
    P ≤ (2:ℝ) ^ ((m:ℝ) - (α-1)/α * (R - D/m) * n) := by
  by_cases hp : 0 < P
  case neg => exact (not_lt.mp hp).trans (by positivity)
  have hα : 0 < α := by linarith
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hr' : (r:ℝ) < m := by exact_mod_cast hr
  have hk : (k:ℝ)*m ≤ n := by exact_mod_cast (show k*m ≤ n by omega)
  have hkd : (k:ℝ)*D ≤ n * (D/m) := by
    rw [← mul_div_assoc, le_div_iff₀ hm', mul_right_comm]
    exact mul_le_mul_of_nonneg_right hk hD
  have he : (α-1)*((k:ℝ)*D+r) ≤ (α-1)*(n*(D/m)+m) :=
    mul_le_mul_of_nonneg_left (add_le_add hkd hr'.le) (by linarith)
  have hl : α * (log2 N + log2 P) ≤ log2 N + (α-1) * ((k:ℝ)*D+r) := by
    have hh := Real.log_le_log (by positivity) h
    rw [Real.log_rpow (by positivity), Real.log_mul hN.ne' hp.ne',
      Real.log_mul hN.ne' (by positivity), Real.log_rpow (by norm_num)] at hh
    unfold log2
    have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
    field_simp
    linarith
  apply le_trans (two_rpow_log2 hp).symm.le
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_sub_comm, div_le_iff₀ hα]
  linarith only [hl, he, hm', mul_le_mul_of_nonneg_left hR (sub_pos.mpr ha).le]

variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X]

noncomputable def renyiMaximum (W : DMC X Y) (Q : ProbDist Y) (α : ℝ) :=
  Finset.univ.sup' Finset.univ_nonempty (renyiRow W Q α)

omit hq hq' [Nonempty X] in
theorem renyiRow_eq (W : DMC X Y) (Q : ProbDist Y) {α : ℝ} (ha : 1 < α)
    (hs : ∀ x y, 0 < W.trans x y → 0 < Q.pmf y) (x : X) :
    renyiRow W Q α x =
      log2 (∑ y, W.trans x y ^ α * Q.pmf y ^ (1 - α)) / (α-1) := by
  unfold renyiRow renyiMoment
  congr 2
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : W.trans x y = 0
  · simp [h, Real.zero_rpow (by linarith : α ≠ 0)]
  have hp := hs x y ((W.nonneg x y).lt_of_ne (Ne.symm h))
  rw [Real.div_rpow (W.nonneg _ _) hp.le, Real.rpow_sub hp, Real.rpow_one]
  ring

omit hq hq' in
theorem renyiRow_le_max (W : DMC X Y) (Q : ProbDist Y) (α : ℝ) (x : X) :
    renyiRow W Q α x ≤ renyiMaximum W Q α := Finset.le_sup' _ (Finset.mem_univ x)

omit hq hq' in
theorem renyiMaximum_nonneg (W : DMC X Y) (Q : ProbDist Y) {α : ℝ} (ha : 1 < α)
    (hs : ∀ x y, 0 < W.trans x y → 0 < Q.pmf y) :
    0 ≤ renyiMaximum W Q α := by
  obtain ⟨x⟩ := ‹Nonempty X›
  refine le_trans ?_ (renyiRow_le_max W Q α x)
  exact div_nonneg (div_nonneg (Real.log_nonneg (renyiMoment_one_le W Q hs ha.le x))
    (Real.log_nonneg (by norm_num))) (sub_nonneg.mpr ha.le)

omit hq hq' in
omit [Nonempty X] in
theorem decoder_sum {M : Type} [Fintype M] [Nonempty M]
    (W : DMC X Y) (e : M → X) (D : DMC Y M) :
    (Fintype.card M:ℝ) * (1 - decoderError W e D) =
      ∑ i, ∑ y, W.trans (e i) y * D.trans y i := by
  have hp : (0:ℝ) < Fintype.card M := Nat.cast_pos.mpr Fintype.card_pos
  unfold decoderError
  rw [sub_sub_cancel, Finset.sum_comm]
  simp only [dmcPrecomp, DMC.joint, ProbDist.uniform, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro y _
  field_simp

/-- The finite strong converse for every stochastic decoder. The bound also
holds at rates for which the displayed exponent is nonpositive. -/
theorem trace_arimoto {M : Type} [Fintype M] [Nonempty M] {m n : ℕ}
    (hm : 0 < m) (hn : m ≤ n) (e : M ↪ (Fin n → Bool))
    (D : DMC (Fin T → Trace n) M) (Q : ProbDist (Fin T → Trace m))
    (hs : ∀ x y, 0 < (traceDMC q hq hq' T m).trans x y → 0 < Q.pmf y)
    {α R : ℝ} (ha : 1 < α) (hR : R ≤ log2 (Fintype.card M) / n) :
    1 - decoderError (traceDMC q hq hq' T n) e D ≤
      (2:ℝ) ^ ((m:ℝ) - (α-1)/α * (R - renyiMaximum (traceDMC q hq hq' T m) Q α / m) * n) := by
  let W := traceDMC q hq hq' T m
  have h0 := reference_base W Q hs ha (renyiRow_le_max W Q α)
  have h1 := trace_reference_blocks q hq hq' T ha h0 (n/m) (n%m)
  rw [Nat.div_add_mod' n m] at h1
  have hr := (le_div_iff₀ (Nat.cast_pos.mpr (hm.trans_le hn))).mp hR
  rw [mul_comm] at hr
  refine arimoto_scalar ha (Nat.cast_pos.mpr Fintype.card_pos) hr
    (renyiMaximum_nonneg W Q ha hs) hm (Nat.mod_lt n hm) (Nat.div_add_mod' n m) ?_
  rw [decoder_sum]
  exact reference_success ha h1 e D

end InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open Lean InfoTheory.PaperProofs.CodedTraceCapacityDeficit in
run_cmd do
  for result in [``trace_reference_product, ``trace_reference_blocks, ``arimoto_scalar, ``renyiRow_eq,
      ``renyiMaximum_nonneg, ``decoder_sum, ``trace_arimoto] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
