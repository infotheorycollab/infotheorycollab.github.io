import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LogEnvelopeMask
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.RateEnvelopeComparison
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.RatePointwiseDrops

/-! The exponential tail bounds for the individual tournament rates and envelopes. -/

noncomputable section

open scoped BigOperators Classical
open Filter InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

theorem tournament_delete_dependence {n : ℕ} (v : Fin n) (ω₁ ω₂ : TournamentBits n)
    (h : ∀ e : { p : Fin n × Fin n // p.1 < p.2 }, e.1.1 ≠ v → e.1.2 ≠ v → ω₁ e = ω₂ e) :
    deleteVertex (tournamentOfBits n ω₁) v = deleteVertex (tournamentOfBits n ω₂) v := by
  cases h₁ : deleteVertex (tournamentOfBits n ω₁) v
  cases h₂ : deleteVertex (tournamentOfBits n ω₂) v
  congr 1
  funext x y
  have hxy : (deleteVertex (tournamentOfBits n ω₁) v).edge x y =
      (deleteVertex (tournamentOfBits n ω₂) v).edge x y := by
    simp only [deleteVertex, tournamentOfBits]
    by_cases hlt : x.1 < y.1
    · simp [hlt, h ⟨(x.1, y.1), hlt⟩ x.2 y.2]
    · by_cases hgt : y.1 < x.1
      · simp [hlt, hgt, h ⟨(y.1, x.1), hgt⟩ y.2 x.2]
      · simp [hlt, hgt]
  rw [h₁, h₂] at hxy
  exact hxy

/-- Use the same finite type enumeration as the generic deletion-drop theorems. -/
noncomputable abbrev tournamentDeletedFintype {n : ℕ} (v : Fin n) : Fintype {u : Fin n // u ≠ v} :=
  @Subtype.fintype (Fin n) (fun u => u ≠ v)
    (fun a => @instDecidableNot (a = v) (Classical.propDecidable (a = v))) (Fin.fintype n)

attribute [local instance] tournamentDeletedFintype

theorem tournamentDelete_card {n : ℕ} (v : Fin n) : Fintype.card {u : Fin n // u ≠ v} = n - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]

private theorem isTournament_delete {V : Type*} {D : DiGraph V} (h : IsTournament D) (v : V) :
    IsTournament (deleteVertex D v) :=
  ⟨fun x y => h.1 x.1 y.1, fun x y hxy => h.2 x.1 y.1 (fun e => hxy (Subtype.ext e))⟩

/-- The deterministic slice bound in a random tournament after deleting any vertex.
The parameter condition allows `t = ⌊log₂ n⌋` for `n ≥ 2`. -/
theorem tournamentDelete_slice_lower {n t : ℕ} (ht : 1 ≤ t) (hn : 2 ^ (t - 1) ≤ n - 1)
    (ω : TournamentBits n) (v : Fin n) (r : ℕ) :
    ((t : ℝ) / 2) ^ r / (t : ℝ) ≤ spernerMaxCode (deleteVertex (tournamentOfBits n ω) v) r := by
  let D := deleteVertex (tournamentOfBits n ω) v
  have hD := isTournament_delete (isTournament_tournamentOfBits n ω) v
  obtain ⟨S, hScard, hS⟩ := tournament_transitive_subtournament D hD t ht
    (by rwa [tournamentDelete_card])
  have hW : (t : ℝ) ^ r ≤ ((r * (t - 1) + 1 : ℕ) : ℝ) * (spernerMaxCode D r : ℝ) := by
    exact_mod_cast deterministic_slice_lower_bound D hD ht S hScard hS r
  have hcoeff : r * (t - 1) + 1 ≤ 2 ^ r * t := by
    have hpow (a : ℕ) : a + 1 ≤ 2 ^ a := by
      induction a with
      | zero => simp
      | succ r ih =>
        rw [pow_succ]
        have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
        omega
    calc
      _ ≤ (r + 1) * t := by
        rw [Nat.add_mul, one_mul]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) ht
      _ ≤ _ := Nat.mul_le_mul_right _ (hpow r)
  have hscaled : (t : ℝ) ^ r ≤ (((2 : ℝ) ^ r) * (t : ℝ)) * (spernerMaxCode D r : ℝ) :=
    hW.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcoeff) (Nat.cast_nonneg _))
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht
  rw [div_le_iff₀ htpos, div_pow, div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ r)]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hscaled

private theorem tail_simplify {M V z : ℝ} (hM : 0 < M) (hV : 0 < V)
    (hMV : M ≤ V) (hz : 0 < z) (hz1 : z ≤ 1) :
    Real.exp (-(z ^ 2 / (2 * V))) + Real.exp (-(z ^ 2 / (2 * V + (2 / 3 : ℝ) * M * z))) ≤
      2 * Real.exp (-(z ^ 2 / (3 * V))) := by
  have hCoef : 0 < (2 / 3 : ℝ) * M := mul_pos (by norm_num) hM
  have hterm : (2 / 3 : ℝ) * M * z ≤ V := by
    have h := mul_le_mul_of_nonneg_left hz1 hCoef.le
    linarith only [h, hM, hMV]
  have hLeft := mul_pos (by norm_num : (0 : ℝ) < 2) hV
  have hRight := add_pos hLeft (mul_pos hCoef hz)
  have h1 := div_le_div_of_nonneg_left (sq_nonneg z) hLeft (show 2 * V ≤ 3 * V by linarith only [hV])
  have h2 := div_le_div_of_nonneg_left (sq_nonneg z) hRight
    (show 2 * V + (2 / 3 : ℝ) * M * z ≤ 3 * V by linarith only [hterm])
  calc
    _ ≤ Real.exp (-(z ^ 2 / (3 * V))) + Real.exp (-(z ^ 2 / (3 * V))) :=
      add_le_add (Real.exp_le_exp.mpr (neg_le_neg h1)) (Real.exp_le_exp.mpr (neg_le_neg h2))
    _ = _ := (two_mul _).symm

private theorem log_tail_simplify {q z : ℝ} (hq : 0 < q) (hq' : q ≤ Real.exp (-1))
    (hz : 0 < z) (hz1 : z ≤ 1) :
    Real.exp (-(z ^ 2 / (2 * (q * (1 - Real.log q) ^ 2)))) +
      Real.exp (-(z ^ 2 / (2 * (q * (1 - Real.log q) ^ 2) +
        (2 / 3 : ℝ) * (q * (1 - Real.log q)) * z))) ≤
      2 * Real.exp (-(z ^ 2 / (3 * (q * (1 - Real.log q) ^ 2)))) := by
  have hqlog : Real.log q ≤ -1 := by simpa using Real.log_le_log hq hq'
  have hG : 1 ≤ 1 - Real.log q := by linarith only [hqlog]
  have hG0 := zero_lt_one.trans_le hG
  have hM := mul_pos hq hG0
  have hV := mul_pos hq (sq_pos_of_pos hG0)
  have hMul : 1 - Real.log q ≤ (1 - Real.log q) ^ 2 := by
    simpa only [pow_one] using pow_le_pow_right₀ hG (show 1 ≤ (2 : ℕ) by omega)
  exact tail_simplify hM hV (mul_le_mul_of_nonneg_left hMul hq.le) hz hz1

set_option maxHeartbeats 2000000 in
/-- The finite-rate exponential concentration bound from Step 1. -/
theorem fixedLength_logRate_tail (hBLM : BoucheronLugosiMassartInput)
    {n t k : ℕ} (hn : 2 ≤ n) (htn : 2 ^ (t - 1) ≤ n - 1) (hk : 1 ≤ k)
    (ht : 1 < t) (htLarge : 6 * (1 + Real.log 2) ≤ Real.log (t : ℝ))
    {s z : ℝ} (hs : 0 < s) (hsk : s ≤ k) (hst : s ≤ Real.sqrt t) (hsLarge : 3 / s ≤ Real.exp (-1))
    (hz : 0 < z) (hz1 : z ≤ 1) :
    let f (ω : TournamentBits n) := spernerLogRate (tournamentOfBits n ω) k
    let q := 3 / s
    randomTournamentProb n (fun ω => |f ω - randomTournamentExpect n f| > z) ≤
      2 * Real.exp (-(z ^ 2 / (3 * (q * (1 - Real.log q) ^ 2)))) := by
  intro f q
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hne (v : Fin n) : Nonempty {u : Fin n // u ≠ v} :=
    Fintype.card_pos_iff.mp (by rw [tournamentDelete_card]; omega)
  let fv (v : Fin n) (ω : TournamentBits n) := spernerLogRate (deleteVertex (tournamentOfBits n ω) v) k
  have hq : 0 < q := by dsimp [q]; positivity
  have hql : Real.log q ≤ -1 := by simpa using Real.log_le_log hq hsLarge
  have hM : 0 < q * (1 - Real.log q) := mul_pos hq (by linarith)
  have hV : 0 < q * (1 - Real.log q) ^ 2 := mul_pos hq (pow_pos (by linarith) _)
  have h (ω : TournamentBits n) := fixedLength_rate_drops (tournamentOfBits n ω) hne hk
    (by exact_mod_cast ht) htLarge hs hsk hst hsLarge
    (tournamentDelete_slice_lower (by omega) htn ω)
  exact (tournament_logRate_tails_of_drops hBLM hM hV f fv
    (fun v ω₁ ω₂ hω => congrArg (fun D => spernerLogRate D k) (tournament_delete_dependence v ω₁ ω₂ hω))
    (fun v ω => (h ω).1 v) (fun ω => (h ω).2) hz).trans (log_tail_simplify hq hsLarge hz hz1)

/-- The finite envelopes inherit the same square-drop bounds, using the length-two
code in a transitive subtournament. -/
private theorem finiteEnvelope_log_drops {V : Type*} [Fintype V] [Nonempty V]
    (D : DiGraph V) (hne : ∀ v : V, Nonempty {u : V // u ≠ v}) {m : ℕ} (hm : 2 ≤ m)
    {s : ℝ} (hs : 0 < s) (hsLarge : 3 / s ≤ Real.exp (-1)) (hsq : s ^ 2 ≤ spernerMaxCode D 2) :
    let Δ (v : V) := Real.log (spernerEnvelope D m) - Real.log (spernerEnvelope (deleteVertex D v) m)
    (∀ v, 0 ≤ Δ v ∧ Δ v ≤ (3 / s) * (1 - Real.log (3 / s))) ∧
      ∑ v, (Δ v) ^ 2 ≤ (3 / s) * (1 - Real.log (3 / s)) ^ 2 := by
  intro Δ
  letI (v : V) : Nonempty {u : V // u ≠ v} := hne v
  obtain ⟨k, hk, hkm, hF⟩ := exists_spernerEnvelope_log_eq_rate D (by omega : 1 ≤ m)
  obtain ⟨C, hC, hCne, hCmax⟩ := exists_positiveLength_optimalCode D hk
  have hCR : (0 : ℝ) < C.card := by exact_mod_cast hCne.card_pos
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hEp : 0 < spernerEnvelope D m := zero_lt_one.trans_le (one_le_spernerEnvelope _ _)
  have hCopt : (C.card : ℝ) = (spernerEnvelope D m) ^ k := by
    apply Real.log_injOn_pos hCR (pow_pos hEp _)
    change Real.log (C.card : ℝ) = Real.log ((spernerEnvelope D m) ^ k)
    rw [Real.log_pow, hF, spernerLogRate, ← hCmax, mul_div_cancel₀ _ hkR.ne']
  have hsE : s ≤ spernerEnvelope D m := by
    have hlog := spernerLogRate_le_logEnvelope D (by omega : 1 ≤ 2) hm
    have hl := Real.log_le_log (sq_pos_of_pos hs) hsq
    rw [Real.log_pow, Nat.cast_ofNat] at hl
    change Real.log (spernerMaxCode D 2 : ℝ) / (2 : ℝ) ≤ Real.log (spernerEnvelope D m) at hlog
    exact (Real.log_le_log_iff hs hEp).mp (by linarith)
  let p (v : V) := codebookVertexFrequency C v
  have hp0 (v : V) : 0 ≤ p v := div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
  have hpSum : ∑ v, p v = 1 := sum_codebookVertexFrequency hk C hCne
  have h (v : V) := logEnvelope_frequency_controls_drop D v hk hkm C hC hCne hCopt
  have hp (v : V) : p v ≤ 3 / s := (h v).2.2.trans
    (div_le_div_of_nonneg_right Real.exp_one_lt_three.le hEp.le |>.trans
      (div_le_div_of_nonneg_left (by norm_num) hs hsE))
  have hb := rate_drop_bounds_of_frequency_cap p Δ (by positivity) hsLarge
    (fun v => ⟨hp0 v, hp v⟩) hpSum (fun v => ⟨(h v).1, (h v).2.1⟩)
  exact ⟨fun v => ⟨(h v).1, hb.1 v⟩, hb.2⟩

private theorem logEnvelope_converges {V : Type*} [Fintype V] [Nonempty V] (D : DiGraph V) :
    Tendsto (fun m : ℕ => Real.log (spernerEnvelope D m)) atTop (nhds (Real.log (expSpernerCapacity D))) :=
  (Real.continuousAt_log (Real.rpow_pos_of_pos (by norm_num) _).ne').tendsto.comp
    (tendsto_spernerEnvelope_expSpernerCapacity D)

set_option maxHeartbeats 2000000 in
/-- Uniform log-envelope tail, with `none` denoting the full capacity envelope. -/
theorem logEnvelope_tournament_tail (hBLM : BoucheronLugosiMassartInput)
    {n t : ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t) (htn : 2 ^ (t - 1) ≤ n)
    (m : Option ℕ) (hm : ∀ l : ℕ, m = some l → 2 ≤ l)
    {s z : ℝ} (hs : 0 < s) (hst : s ≤ Real.sqrt t) (hsLarge : 3 / s ≤ Real.exp (-1))
    (hz : 0 < z) (hz1 : z ≤ 1) :
    let f (ω : TournamentBits n) := match m with
      | none => Real.log (expSpernerCapacity (tournamentOfBits n ω))
      | some l => Real.log (spernerEnvelope (tournamentOfBits n ω) l)
    let q := 3 / s
    randomTournamentProb n (fun ω => |f ω - randomTournamentExpect n f| > z) ≤
      2 * Real.exp (-(z ^ 2 / (3 * (q * (1 - Real.log q) ^ 2)))) := by
  intro f q
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hne (v : Fin n) : Nonempty {u : Fin n // u ≠ v} :=
    Fintype.card_pos_iff.mp (by rw [tournamentDelete_card]; omega)
  letI (v : Fin n) : Nonempty {u : Fin n // u ≠ v} := hne v
  let deleted (v : Fin n) (D : DiGraph {u : Fin n // u ≠ v}) : ℝ := match m with
    | none => Real.log (expSpernerCapacity D)
    | some l => Real.log (spernerEnvelope D l)
  let fv (v : Fin n) (ω : TournamentBits n) := deleted v (deleteVertex (tournamentOfBits n ω) v)
  have hq : 0 < q := by dsimp [q]; positivity
  have hql : Real.log q ≤ -1 := by simpa using Real.log_le_log hq hsLarge
  have hM : 0 < q * (1 - Real.log q) := mul_pos hq (by linarith)
  have hV : 0 < q * (1 - Real.log q) ^ 2 := mul_pos hq (pow_pos (by linarith) _)
  have hbound (ω : TournamentBits n) (l : ℕ) (hl : 2 ≤ l) :
      let Δ (v : Fin n) := Real.log (spernerEnvelope (tournamentOfBits n ω) l) -
        Real.log (spernerEnvelope (deleteVertex (tournamentOfBits n ω) v) l)
      (∀ v, 0 ≤ Δ v ∧ Δ v ≤ q * (1 - Real.log q)) ∧
        ∑ v, (Δ v) ^ 2 ≤ q * (1 - Real.log q) ^ 2 := by
    let D := tournamentOfBits n ω
    have hD := isTournament_tournamentOfBits n ω
    obtain ⟨S, hScard, hS⟩ := tournament_transitive_subtournament D hD t ht (by simpa using htn)
    have hW : (t : ℝ) ≤ spernerMaxCode D 2 := by
      exact_mod_cast spernerMaxCode_two_ge_trans D hD ht S hScard hS
    have hsq := pow_le_pow_left₀ hs.le hst 2
    rw [Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
    simpa only [q, D] using finiteEnvelope_log_drops D hne hl hs hsLarge (hsq.trans hW)
  refine (tournament_logRate_tails_of_drops hBLM hM hV f fv
    (fun v ω₁ ω₂ hω => congrArg (deleted v) (tournament_delete_dependence v ω₁ ω₂ hω)) ?_ ?_ hz).trans
    (log_tail_simplify hq hsLarge hz hz1)
  · intro v ω
    cases m with
    | some l => exact (hbound ω l (hm l rfl)).1 v
    | none =>
      have hlim := (logEnvelope_converges (tournamentOfBits n ω)).sub
        (logEnvelope_converges (deleteVertex (tournamentOfBits n ω) v))
      exact ⟨ge_of_tendsto hlim (eventually_atTop.mpr ⟨2, fun l hl => ((hbound ω l hl).1 v).1⟩),
        le_of_tendsto hlim (eventually_atTop.mpr ⟨2, fun l hl => ((hbound ω l hl).1 v).2⟩)⟩
  · intro ω
    cases m with
    | some l => exact (hbound ω l (hm l rfl)).2
    | none =>
      let d (l : ℕ) (v : Fin n) := Real.log (spernerEnvelope (tournamentOfBits n ω) l) -
        Real.log (spernerEnvelope (deleteVertex (tournamentOfBits n ω) v) l)
      have hlim (S : Finset (Fin n)) : Tendsto (fun l : ℕ => ∑ v ∈ S, (d l v) ^ 2) atTop
          (nhds (∑ v ∈ S, (f ω - fv v ω) ^ 2)) := by
        induction S using Finset.induction_on with
        | empty => simpa using tendsto_const_nhds
        | @insert v S hv ih =>
          simp only [Finset.sum_insert hv]
          exact (((logEnvelope_converges (tournamentOfBits n ω)).sub
            (logEnvelope_converges (deleteVertex (tournamentOfBits n ω) v))).pow 2).add ih
      exact le_of_tendsto (hlim Finset.univ) (eventually_atTop.mpr ⟨2, fun l hl => (hbound ω l hl).2⟩)

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
