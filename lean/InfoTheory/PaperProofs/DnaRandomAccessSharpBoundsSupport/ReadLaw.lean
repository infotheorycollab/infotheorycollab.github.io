import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import InfoTheory.PaperProofs.DnaRandomAccessSharpBoundsSupport.PropProjResidual
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Relate the subspace recursion to product probabilities on actual read words.
The cumulative law on each principal ideal is geometric in the number of reads.
Triangular subtraction then gives the convergent series on each proper state. -/

noncomputable section
namespace InfoTheory.PaperProofs.DnaRandomAccessSharpBounds
open Finset Classical

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}

def wordSpace {n : ℕ} (w : Fin n → ProjLine F k) : Submodule F (Fin k → F) :=
  ⨆ i, (w i).1

def wordMass (P : ProjDist F k) (n : ℕ) (w : Fin n → ProjLine F k) : ℝ :=
  ∏ i, P.prob (w i)

def stateMass (P : ProjDist F k) (V : Submodule F (Fin k → F)) (n : ℕ) : ℝ :=
  ∑ w : Fin n → ProjLine F k with wordSpace w = V, wordMass P n w

theorem wordMass_cumulative (P : ProjDist F k) (V : Submodule F (Fin k → F)) (n : ℕ) :
    ∑ U : Submodule F (Fin k → F) with U ≤ V, stateMass P U n = subProb P V ^ n := by
  unfold stateMass subProb
  rw [Finset.sum_fiberwise_eq_sum_filter, Finset.sum_pow']
  unfold wordMass
  apply sum_congr _ (fun _ _ => rfl)
  ext w
  simp [Fintype.mem_piFinset, wordSpace, iSup_le_iff]

theorem stateMass_hasSum (P : ProjDist F k) (V : Submodule F (Fin k → F)) (hV : V ≠ ⊤) :
    HasSum (stateMass P V) (occTime P V) := by
  let s := univ.filter (fun U : Submodule F (Fin k → F) => U ≤ V)
  have hm : V ∈ s := mem_filter.mpr ⟨mem_univ _, le_rfl⟩
  have ha : HasSum (fun n => ∑ U ∈ s, stateMass P U n) (∑ U ∈ s, occTime P U) := by
    simp only [s, wordMass_cumulative, sum_occTime_le_eq_inv P hV]
    exact hasSum_geometric_of_lt_one (subProb_nonneg P V) (subProb_lt_one P hV)
  have hb : HasSum (fun n => ∑ U ∈ s.erase V, stateMass P U n)
      (∑ U ∈ s.erase V, occTime P U) := by
    apply hasSum_sum (f := stateMass P) (a := occTime P)
    intro U hU
    have h := mem_erase.mp hU
    have hle := (mem_filter.mp h.2).2
    exact stateMass_hasSum P U (fun e => hV (top_unique (e ▸ hle)))
  have hc := ha.sub hb
  simpa only [Finset.sum_erase_eq_sub hm, sub_sub_cancel] using hc
termination_by Module.finrank F V
decreasing_by
  exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle h.1)

theorem wordMass_event_hasSum (P : ProjDist F k) (Q : Submodule F (Fin k → F) → Prop)
    [DecidablePred Q] (hQ : ¬ Q ⊤) :
    HasSum (fun n => ∑ w : Fin n → ProjLine F k with Q (wordSpace w), wordMass P n w)
      (∑ V with Q V, occTime P V) := by
  have h := hasSum_sum (s := univ.filter Q) (f := stateMass P) (a := occTime P)
    (fun V hV => stateMass_hasSum P V (fun e => hQ (e ▸ (mem_filter.mp hV).2)))
  simpa only [stateMass, Finset.sum_fiberwise_eq_sum_filter, mem_filter, mem_univ,
    true_and] using h

/-- The read-count tail formula, with all finite words weighted by their iid probability. -/
theorem expTau_read_law (P : ProjDist F k) (i : Fin k) :
    HasSum (fun n => ∑ w : Fin n → ProjLine F k with
      stdBasisVec F i ∉ wordSpace w, wordMass P n w) (expTau P i) :=
  wordMass_event_hasSum P (fun V => stdBasisVec F i ∉ V) (by simp)

/-- On the same product law the projection uses the same clock, retaining null draws. -/
theorem expTauProj_read_law (P : ProjDist F k) (i j : Fin k) :
    HasSum (fun n => ∑ w : Fin n → ProjLine F k with
      stdBasisVec F i ∉ wordSpace w ⊔ (stdBasisLine F j).1, wordMass P n w)
      (expTauProj P i j) :=
  wordMass_event_hasSum P (fun V => stdBasisVec F i ∉ V ⊔ (stdBasisLine F j).1) (by simp)

omit [Fintype F] [DecidableEq F] in
theorem event_on_arrival_clock (L : ℕ → ProjLine F k) {i j : Fin k} (hij : i ≠ j)
    (hi : ∃ t, stdBasisVec F i ∈ discreteSpan L t)
    (hj : ∃ t, stdBasisVec F j ∈ discreteSpan L t)
    (S : ℕ → ℝ) (hS : StrictMono S) :
    (S (projHitTime L i j) < S (hitTime L i) ↔ hitTime L i = hitTime L j) ∧
    (hitTime L i = hitTime L j ↔ S (hitTime L i) = S (hitTime L j)) :=
  ⟨hS.lt_iff_lt.trans (prop_proj_residual_part1_event L hij hi hj), hS.injective.eq_iff.symm⟩

/-- A projected read conditioned on the complement of the deleted line.
Work with lifts of quotient lines, so repeated projected images automatically
contribute their summed probabilities. -/
def condProb (P : ProjDist F k) (J L : ProjLine F k) : ℝ :=
  if L = J then 0 else P.prob L / (1 - P.prob J)

def condState (P : ProjDist F k) (J : ProjLine F k)
    (V : Submodule F (Fin k → F)) (n : ℕ) : ℝ :=
  ∑ w : Fin n → ProjLine F k with wordSpace w ⊔ J.1 = V, ∏ i, condProb P J (w i)

def liftedTime (P : ProjDist F k) (J : ProjLine F k)
    (V : Submodule F (Fin k → F)) : ℝ :=
  ∑ U : Submodule F (Fin k → F) with U ⊔ J.1 = V, occTime P U

lemma condProb_le (P : ProjDist F k) (J : ProjLine F k) (V : Submodule F (Fin k → F))
    (hle : J.1 ≤ V) :
    ∑ L : ProjLine F k with L.1 ≤ V, condProb P J L =
      (subProb P V - P.prob J) / (1 - P.prob J) := by
  let s := univ.filter (fun L : ProjLine F k => L.1 ≤ V)
  have hm : J ∈ s := mem_filter.mpr ⟨mem_univ _, hle⟩
  change ∑ L ∈ s, condProb P J L = ((∑ L ∈ s, P.prob L) - P.prob J) / _
  rw [← sum_erase_eq_sub hm, sum_div, ← add_sum_erase s (condProb P J) hm]
  simp only [condProb, ite_true, zero_add]
  exact sum_congr rfl fun L hL => ite_eq_right (mem_erase.mp hL).1

lemma condState_cumulative (P : ProjDist F k) (J : ProjLine F k)
    (V : Submodule F (Fin k → F)) (hV : V ≠ ⊤) :
    HasSum (fun n => ∑ U with U ≤ V, condState P J U n)
      ((1 - P.prob J) * ∑ U with U ≤ V, liftedTime P J U) := by
  by_cases hle : J.1 ≤ V
  · have he : ∀ n, ∑ U with U ≤ V, condState P J U n =
        ((subProb P V - P.prob J) / (1 - P.prob J)) ^ n := by
      intro n
      unfold condState
      rw [sum_fiberwise_eq_sum_filter, ← condProb_le P J V hle, sum_pow']
      apply sum_congr _ (fun _ _ => rfl)
      ext w
      simp [Fintype.mem_piFinset, wordSpace, iSup_le_iff, sup_le_iff, hle]
    have hc : ∑ U with U ≤ V, liftedTime P J U = (1 - subProb P V)⁻¹ := by
      unfold liftedTime
      rw [sum_fiberwise_eq_sum_filter, ← sum_occTime_le_eq_inv P hV]
      apply sum_congr _ (fun _ _ => rfl)
      ext U
      simp [sup_le_iff, hle]
    have hh : P.prob J ≤ subProb P V := by
      simpa only [subProb_line] using subProb_mono P hle
    have hv := subProb_lt_one P hV
    have hp := sub_pos.mpr (lt_of_le_of_lt hh hv)
    have hinv : (1 - P.prob J) * (1 - subProb P V)⁻¹ =
        (1 - (subProb P V - P.prob J) / (1 - P.prob J))⁻¹ := by
      rw [show 1 - (subProb P V - P.prob J) / (1 - P.prob J) = (1 - subProb P V) / (1 - P.prob J) by field_simp; ring, inv_div, div_eq_mul_inv]
    simp_rw [he, hc, hinv]
    exact hasSum_geometric_of_lt_one (div_nonneg (sub_nonneg.mpr hh) hp.le)
      ((div_lt_one hp).mpr (by linarith))
  · simp only [condState, liftedTime, sum_fiberwise_eq_sum_filter]
    simp [sup_le_iff, hle]

theorem condState_hasSum (P : ProjDist F k) (J : ProjLine F k)
    (V : Submodule F (Fin k → F)) (hV : V ≠ ⊤) :
    HasSum (condState P J V) ((1 - P.prob J) * liftedTime P J V) := by
  let s := univ.filter (fun U : Submodule F (Fin k → F) => U ≤ V)
  have hm : V ∈ s := mem_filter.mpr ⟨mem_univ _, le_rfl⟩
  have ha := condState_cumulative P J V hV
  rw [mul_sum] at ha
  have hb : HasSum (fun n => ∑ U ∈ s.erase V, condState P J U n)
      (∑ U ∈ s.erase V, (1 - P.prob J) * liftedTime P J U) := by
    apply hasSum_sum (f := condState P J) (a := fun U => (1 - P.prob J) * liftedTime P J U)
    intro U hU
    have h := mem_erase.mp hU
    have hle := (mem_filter.mp h.2).2
    exact condState_hasSum P J U (fun e => hV (top_unique (e ▸ hle)))
  simpa only [Finset.sum_erase_eq_sub hm, s, sub_sub_cancel] using ha.sub hb
termination_by Module.finrank F V
decreasing_by
  exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle h.1)

theorem projected_read_law (P : ProjDist F k) (i j : Fin k) :
    HasSum (fun n => ∑ w : Fin n → ProjLine F k with
      stdBasisVec F i ∉ wordSpace w ⊔ (stdBasisLine F j).1,
      ∏ r, condProb P (stdBasisLine F j) (w r))
      ((1 - P.prob (stdBasisLine F j)) * expTauProj P i j) := by
  let J := stdBasisLine F j
  have h := hasSum_sum (s := univ.filter (fun V : Submodule F (Fin k → F) => stdBasisVec F i ∉ V))
    (f := condState P J) (a := fun V => (1 - P.prob J) * liftedTime P J V)
    (fun V hV => condState_hasSum P J V (fun e => (mem_filter.mp hV).2 (e.symm ▸ Submodule.mem_top)))
  rw [← mul_sum] at h
  simpa only [condState, liftedTime, sum_fiberwise_eq_sum_filter, mem_filter, mem_univ,
    true_and, J, expTauProj] using h

open Filter Topology

/-- Projection comparison with the full unweighted equality criterion.
The bound is expressed by a convergent majorant. No boundedness assumption
on the projected excesses is made. -/
theorem prop_proj_residual_part3_limit (T W : ℝ) (A R m : ℕ → ℝ)
    (p B : (k : ℕ) → Fin k → ℝ)
    (ha : Tendsto (fun k => A k - k * T) atTop (𝓝 0))
    (hw : Tendsto (fun k => ∑ j, p k j) atTop (𝓝 W))
    (hm : Tendsto m atTop (𝓝 0))
    (hp : ∀ᶠ k in atTop, ∀ j, 0 ≤ p k j ∧ p k j ≤ m k)
    (hb : ∀ᶠ (k : ℕ) in atTop, ∀ j, ((k : ℝ) - 1) * T ≤ B k j)
    (hr : ∀ᶠ k in atTop, R k = A k - (1 / (k : ℝ)) * ∑ j, B k j / (1 - p k j)) :
    (∃ U : ℕ → ℝ, Tendsto U atTop (𝓝 ((1 - W) * T)) ∧ ∀ᶠ k in atTop, R k ≤ U k) ∧
    (Tendsto R atTop (𝓝 ((1 - W) * T)) ↔
      Tendsto (fun (k : ℕ) => (1 / (k : ℝ)) * ∑ j, B k j - ((k : ℝ) - 1) * T) atTop (𝓝 0)) := by
  let w (k : ℕ) := ∑ j, p k j
  let q (k : ℕ) := ∑ j, p k j ^ 2 / (1 - p k j)
  let D (k : ℕ) := (1 / (k : ℝ)) * ∑ j, B k j - ((k : ℝ) - 1) * T
  let Z (k : ℕ) := (1 / (k : ℝ)) * ∑ j, (B k j - ((k : ℝ) - 1) * T) / (1 - p k j)
  let U (k : ℕ) := A k - k * T + (1 - w k) * T -
    (1 - 1 / (k : ℝ)) * T * q k + 1 / (k : ℝ) * T * w k
  have hf : ∀ᶠ k in atTop, 1 ≤ k ∧ m k < 1 / 2 ∧
      (∀ j, 0 ≤ p k j ∧ p k j ≤ m k) ∧ (∀ j, ((k : ℝ) - 1) * T ≤ B k j) :=
    (eventually_ge_atTop 1).and ((hm.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).and
      (hp.and hb))
  have hq : Tendsto q atTop (𝓝 0) := by
    have hx : Tendsto (fun k => 2 * m k * w k) atTop (𝓝 0) := by
      simpa [w] using (hm.const_mul 2).mul hw
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hx ?_ ?_
    · filter_upwards [hf] with k hk
      exact sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (by linarith [(hk.2.2.1 j).2, hk.2.1])
    · filter_upwards [hf] with k hk
      unfold w q
      rw [mul_sum]
      apply sum_le_sum
      intro j _
      obtain ⟨hn, hl⟩ := hk.2.2.1 j
      have hd : 1/2 ≤ 1 - p k j := by linarith [hk.2.1]
      calc
        _ ≤ p k j ^ 2 / (1/2) := div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hd
        _ ≤ _ := by nlinarith
  have hi : Tendsto (fun k : ℕ => 1 / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hu : Tendsto U atTop (𝓝 ((1 - W) * T)) := by
    simpa [U, w] using ((ha.add ((tendsto_const_nhds (x := (1:ℝ)) |>.sub hw).mul_const T)).sub
      (((tendsto_const_nhds (x := (1:ℝ)) |>.sub hi).mul_const T).mul hq)).add
        ((hi.mul_const T).mul hw)
  have hs : ∀ᶠ k in atTop, R k = U k - Z k ∧ 0 ≤ D k ∧ D k ≤ Z k ∧ Z k ≤ 2 * D k := by
    filter_upwards [hf, hr] with k hk hR
    obtain ⟨hk, hmk, hpk, hbk⟩ := hk
    have hkn : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have he : D k = (1 / (k : ℝ)) * ∑ j, (B k j - ((k : ℝ) - 1) * T) := by
      simp only [D, sum_sub_distrib, sum_const, card_fin, nsmul_eq_mul]
      field_simp
    rw [he]
    refine ⟨?_, mul_nonneg (by positivity) (sum_nonneg fun j _ => sub_nonneg.mpr (hbk j)), ?_, ?_⟩
    · rw [hR, prop_proj_residual_part3_identity hk T (A k) (B k) (p k)
        (fun j => (hpk j).1) (fun j => by linarith [(hpk j).2]) hbk]
      unfold U Z w q
      field_simp
    · refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by positivity)
      intro j _
      rw [le_div_iff₀ (by linarith [(hpk j).2] : 0 < 1 - p k j)]
      nlinarith [hbk j, (hpk j).1]
    · rw [mul_left_comm (2:ℝ), mul_sum]
      refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by positivity)
      intro j _
      rw [div_le_iff₀ (by linarith [(hpk j).2] : 0 < 1 - p k j)]
      nlinarith [mul_nonneg (sub_nonneg.mpr (hbk j)) (show 0 ≤ 1/2 - p k j by linarith [(hpk j).2])]
  refine ⟨⟨U, hu, ?_⟩, ?_, ?_⟩
  · filter_upwards [hs] with k hk
    exact hk.1.le.trans (sub_le_self _ (hk.2.1.trans hk.2.2.1))
  · intro h
    have ht : Tendsto (fun k => U k - R k) atTop (𝓝 0) := by simpa using hu.sub h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (hs.mono fun k hk => hk.2.1) ?_
    filter_upwards [hs] with k hk
    rw [hk.1, sub_sub_cancel]
    exact hk.2.2.1
  · intro h
    have ht : Tendsto (fun k => 2 * D k) atTop (𝓝 0) := by simpa [D] using h.const_mul 2
    have hz : Tendsto Z atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
        (hs.mono fun k hk => hk.2.1.trans hk.2.2.1) (hs.mono fun k hk => hk.2.2.2)
    simpa using (hu.sub hz).congr' (hs.mono fun k hk => hk.1.symm)
/-- Average of the projected tail sums, omitting the deleted index. -/
def projectedAverage (P : ProjDist F k) (j : Fin k) : ℝ :=
  (1 / ((k : ℝ) - 1)) * ∑ i ∈ univ.erase j,
    (1 - P.prob (stdBasisLine F j)) * expTauProj P i j

theorem residual_projection_average (P : ProjDist F k) (hk : 2 ≤ k) :
    Ravg P = Tavg P - (1 / (k : ℝ)) * ∑ j, projectedAverage P j /
      (1 - P.prob (stdBasisLine F j)) := by
  have hp : ∀ j : Fin k, P.prob (stdBasisLine F j) < 1 := by
    intro j
    rw [← subProb_line P]
    apply subProb_lt_one
    intro h
    have e := (stdBasisLine F j).2
    rw [h, finrank_top, Module.finrank_fin_fun] at e
    omega
  have he : ∀ j : Fin k, projectedAverage P j / (1 - P.prob (stdBasisLine F j)) =
      (1 / ((k : ℝ) - 1)) * ∑ i ∈ univ.erase j, expTauProj P i j := by
    intro j
    have hne := (sub_pos.mpr (hp j)).ne'
    unfold projectedAverage
    rw [← mul_sum, div_eq_iff hne]
    ring
  have hswap : ∑ i, ∑ j ∈ univ.erase i, expTauProj P i j =
      ∑ j, ∑ i ∈ univ.erase j, expTauProj P i j := by
    simp_rw [sum_erase_eq_sub (mem_univ _), sum_sub_distrib]
    rw [sum_comm]
  have hc : ∀ i : Fin k, ∑ _j ∈ univ.erase i, expTau P i = ((k : ℝ) - 1) * expTau P i := by
    intro i
    rw [sum_const, card_erase_of_mem (mem_univ i), card_fin, nsmul_eq_mul,
      Nat.cast_sub (by omega), Nat.cast_one]
  unfold Ravg Tavg
  simp_rw [sum_sub_distrib, hc, he]
  rw [hswap, ← mul_sum, ← mul_sum]
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h0 : (k : ℝ) ≠ 0 := by linarith
  have h1 : (k : ℝ) - 1 ≠ 0 := by linarith
  field_simp

open MeasureTheory

/-- Integrating the Poisson mixture of the finite-word failure probabilities
recovers the discrete mean. A summable absolute integral is supplied by the
gamma integral, so this also applies to signed differences of two tails. -/
theorem poisson_read_integral {f : ℕ → ℝ} {a : ℝ} (h : HasSum f a) :
    (∫ x : ℝ in Set.Ioi 0, ∑' n : ℕ, Real.exp (-x) * x ^ n / n.factorial * f n) = a := by
  let g (n : ℕ) (x : ℝ) := Real.exp (-x) * x ^ n / n.factorial * f n
  have hi (n : ℕ) : IntegrableOn (g n) (Set.Ioi 0) := by
    have hc := Real.GammaIntegral_convergent (by positivity : 0 < (n : ℝ) + 1)
    simp only [add_sub_cancel_right, Real.rpow_natCast] at hc
    exact (hc.div_const (n.factorial : ℝ)).mul_const (f n)
  have hg (n : ℕ) : (∫ x : ℝ in Set.Ioi 0, g n x) = f n := by
    have he := Real.Gamma_eq_integral (by positivity : 0 < (n : ℝ) + 1)
    rw [Real.Gamma_nat_eq_factorial] at he
    simp only [add_sub_cancel_right, Real.rpow_natCast] at he
    have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    unfold g
    rw [integral_mul_const, integral_div, ← he, div_self hf, one_mul]
  have hs : Summable (fun n => ∫ x : ℝ in Set.Ioi 0, ‖g n x‖) := by
    apply h.summable.norm.congr
    intro n
    rw [← hg n, Real.norm_eq_abs]
    rcases le_total 0 (f n) with hn | hn
    · have he : (fun x => ‖g n x‖) =ᵐ[volume.restrict (Set.Ioi 0)] g n := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx' : 0 < x := hx
        exact Real.norm_of_nonneg (by unfold g; positivity)
      rw [integral_congr_ae he, hg, abs_of_nonneg hn]
    · have he : (fun x => ‖g n x‖) =ᵐ[volume.restrict (Set.Ioi 0)] fun x => -g n x := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx' : 0 < x := hx
        exact Real.norm_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn)
      rw [integral_congr_ae he, integral_neg, hg, abs_of_nonpos hn]
  have ht := integral_tsum_of_summable_integral_norm (F := g)
    (μ := volume.restrict (Set.Ioi 0)) hi hs
  simp_rw [hg] at ht
  exact ht.symm.trans h.tsum_eq

theorem occTime_continuous (P : ProjDist F k) (V : Submodule F (Fin k → F)) (hV : V ≠ ⊤) :
    (∫ x : ℝ in Set.Ioi 0, ∑' n : ℕ, Real.exp (-x) * x ^ n / n.factorial * stateMass P V n) =
      occTime P V :=
  poisson_read_integral (stateMass_hasSum P V hV)

theorem projection_continuous (P : ProjDist F k) (i j : Fin k) :
    (∫ x : ℝ in Set.Ioi 0, ∑' n : ℕ, Real.exp (-x) * x ^ n / n.factorial *
      ((∑ w : Fin n → ProjLine F k with stdBasisVec F i ∉ wordSpace w, wordMass P n w) -
       (∑ w : Fin n → ProjLine F k with stdBasisVec F i ∉ wordSpace w ⊔ (stdBasisLine F j).1,
        wordMass P n w))) = expTau P i - expTauProj P i j :=
  poisson_read_integral ((expTau_read_law P i).sub (expTauProj_read_law P i j))


section Innovation
local notation "Space" => Submodule F (Fin k → F)

/-- Probability of leaving V by a rank jump. A path can do this at most once. -/
def visitMass (P : ProjDist F k) (V : Space) : ℝ := occTime P V * (1 - subProb P V)

theorem visitMass_exit (P : ProjDist F k) (V : Space) (hV : V ≠ ⊤) :
    HasSum (fun n => stateMass P V n *
      (∑ A : ProjLine F k with ¬ A.1 ≤ V, P.prob A)) (visitMass P V) := by
  have he : ∑ A : ProjLine F k with ¬ A.1 ≤ V, P.prob A = 1 - subProb P V := by
    unfold subProb
    rw [eq_sub_iff_add_eq, add_comm]
    exact (sum_filter_add_sum_filter_not univ (fun A : ProjLine F k => A.1 ≤ V) P.prob).trans P.sum_one
  simp_rw [he]
  exact (stateMass_hasSum P V hV).mul_right _

lemma visitMass_rank (P : ProjDist F k) {d : ℕ} (hd : d < k) :
    ∑ V ∈ univ.filter (fun V : Space => Module.finrank F V = d), visitMass P V = 1 := by
  induction d with
  | zero =>
    simp [Submodule.finrank_eq_zero, visitMass, sum_filter, occTime_bot, subProb_bot]
  | succ d ih =>
    have he : ∀ V : Space, (if Module.finrank F V = d+1 then visitMass P V else 0) =
        ∑ W : Space, if Module.finrank F W = d then
          (if isSubspaceCover W V then occTime P W * (subProb P V - subProb P W) else 0)
        else 0 := by
      intro V
      by_cases h : Module.finrank F V = d+1
      · have hn : V ≠ ⊥ := by intro e; rw [e, finrank_bot] at h; omega
        have ht : V ≠ ⊤ := by
          intro e; rw [e, finrank_top, Module.finrank_fin_fun] at h; omega
        have hx := sub_pos.mpr (subProb_lt_one P ht)
        rw [ite_eq_left h, visitMass, occTime_of_ne_bot P hn, mul_comm, ← mul_assoc,
          mul_inv_cancel₀ hx.ne', one_mul, sum_filter]
        apply sum_congr rfl
        intro W _
        by_cases hc : isSubspaceCover W V
        · have := hc.2
          rw [ite_eq_left (show Module.finrank F W = d by omega)]
        simp [hc]
      · rw [ite_eq_right h]
        symm
        apply sum_eq_zero
        intro W _
        by_cases hw : Module.finrank F W = d
        · have hc : ¬ isSubspaceCover W V := fun h' => h (h'.2.symm.trans (by rw [hw]))
          simp [hc]
        simp [hw]
    rw [sum_filter]
    simp_rw [he]
    rw [sum_comm, ← ih (by omega), sum_filter]
    apply sum_congr rfl
    intro W _
    by_cases hw : Module.finrank F W = d
    · simp only [ite_eq_left hw, ← sum_filter, ← mul_sum, visitMass]
      have hs := sum_cover_subProb_sub P (le_top : W ≤ ⊤)
      simp only [le_top, and_true, subProb_top] at hs
      rw [hs]
    simp [hw]

/-- The expectation over the visited state before each innovation, with
the geometric holding factor kept separate from its probability. -/
theorem innovation_expectation (P : ProjDist F k) :
    Ravg P = 1 / ((k:ℝ) * ((k:ℝ)-1)) *
      ∑ d ∈ range k, ∑ V ∈ univ.filter (fun V : Space => Module.finrank F V = d),
        visitMass P V * (simRecCount V / (1 - subProb P V)) := by
  rw [prop_proj_residual_part1_innovation]
  congr 1
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro V _
  by_cases h : V = ⊤
  · subst V; simp [finrank_top]
  have ht := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr h)
  rw [finrank_top, Module.finrank_fin_fun] at ht
  rw [ite_eq_left h, sum_eq_single_of_mem (Module.finrank F V) (mem_range.mpr ht)
    (fun b _ hb => ite_eq_right (Ne.symm hb)), ite_eq_left rfl, visitMass]
  rw [mul_assoc, mul_div_cancel₀ _ (sub_pos.mpr (subProb_lt_one P h)).ne', mul_comm]

end Innovation

end InfoTheory.PaperProofs.DnaRandomAccessSharpBounds
