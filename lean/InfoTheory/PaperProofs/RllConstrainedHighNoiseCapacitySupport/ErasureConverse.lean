import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ErasureChannel

/-! BEC pair converse. Only one- and two-site translation invariance is
needed, and the proof applies without the (1,∞) constraint. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open InfoTheory.Bridge Finset Filter
open scoped Topology
noncomputable section

abbrev Words (n : ℕ) := Fin n → Bool

def bitAt {n : ℕ} (i : ℕ) (x : Words n) := if h : i < n then x ⟨i,h⟩ else false

/-- Marginal sign mean and modulated pair moments on every translated
one-site and two-site window. The XOR sign equals the product of signs. -/
structure Moments (P : ∀ n, ProbDist (Words n)) (d : ℝ) (r : ℕ → ℝ) : Prop where
  single : ∀ n i, i < n → meanSign ((P n).map (bitAt i)) = d
  pair : ∀ n i k, i < n → k ≤ i →
    (-1:ℝ)^k * meanSign ((P n).map (fun x => bitAt i x ^^ bitAt (i-k) x)) = r k

/-- Finite-dimensional description of a stationary binary source. Translation
of a contiguous subword has the same law, including both marginalizations. -/
structure StationaryInput where
  law : ∀ n, ProbDist (Words n)
  window : ∀ n i m, i + m ≤ n →
    (law n).map (fun x (j : Fin m) => bitAt (i+j.val) x) = law m

def StationaryInput.bias (S : StationaryInput) :=
  meanSign ((S.law 1).map (bitAt 0))

def StationaryInput.r (S : StationaryInput) (k : ℕ) :=
  (-1:ℝ)^k * meanSign ((S.law (k+1)).map (fun x => bitAt k x ^^ bitAt 0 x))

theorem StationaryInput.moments (S : StationaryInput) : Moments S.law S.bias S.r := by
  constructor
  · intro n i hi
    unfold StationaryInput.bias
    rw [← S.window n i 1 hi, map_comp_eq]
    simp [Function.comp_def, bitAt]
    rfl
  · intro n i k hi hk
    unfold StationaryInput.r
    rw [← S.window n (i-k) (k+1) (by omega), map_comp_eq]
    simp [Function.comp_def, bitAt, Nat.sub_add_cancel hk]

theorem deficit_phase (u : ℝ) (k : ℕ) : deficit ((-1:ℝ)^k * u) = deficit u := by
  have hn : ∀ x, deficit (-x) = deficit x := by
    intro x
    unfold deficit
    rw [show (1 - -x)/2 = 1 - (1-x)/2 by ring, Real.binEntropy_one_sub]
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_neg_one, neg_mul, hn, ih]

/-- A pointwise lower bound on expected entropy deficits after K steps
gives a block bound including the precise startup loss. -/
theorem accumulate (t L c : ℝ) (ht : 0 ≤ t) (n K : ℕ) (H : Finset ℕ → ℝ)
    (he : H ∅ = 0)
    (hg : ∀ i < n, let a := maskAvg t i (fun M => L + H M - H (insert i M));
                   0 ≤ a ∧ (K ≤ i → c ≤ a)) :
    ((n-K:ℕ):ℝ)*t*c ≤ (n:ℝ)*t*L - maskAvg t n H := by
  induction n with
  | zero => simp [maskAvg, he]
  | succ n ih =>
    have h := ih (fun i hi => hg i (by omega))
    have hstep := hg n (by omega)
    dsimp only at hstep
    rw [maskAvg_gap t L n H (fun M => H (insert n M))] at hstep
    rw [maskAvg, Nat.cast_succ]
    by_cases hn : K ≤ n
    · rw [Nat.succ_sub hn, Nat.cast_succ]
      linarith only [h, mul_le_mul_of_nonneg_left (hstep.2 hn) ht]
    · rw [Nat.sub_eq_zero_of_le (by omega : n+1 ≤ K), Nat.cast_zero]
      rw [Nat.sub_eq_zero_of_le (by omega : n ≤ K), Nat.cast_zero] at h
      linarith only [h, mul_nonneg ht hstep.1]

def pairCost (t d : ℝ) (r : ℕ → ℝ) (K : ℕ) :=
  (1-2*(K:ℝ)*t)*(d^2/2) + t*(∑ j ∈ range K, deficit (r (j+1))) - (K:ℝ)^2*t^2

variable {P : ∀ n, ProbDist (Words n)} {d t : ℝ} {r : ℕ → ℝ}

theorem bec_block (hs : Moments P d r) (ht : 0 ≤ t) (hu : t ≤ 1)
    (n K : ℕ) (hK : K*t ≤ 1/2) :
    ((n-K:ℕ):ℝ)*t*pairCost t d r K ≤
      (n:ℝ)*t*Real.log 2 - Real.log 2*(bec t ht hu n).mutualInfo (P n) := by
  rw [bec_mi]
  apply accumulate t (Real.log 2) _ ht n K (obsH (P n) bitAt n) (obsH_empty _ _ _)
  intro i hi
  have hb := (bool_deficit ((P n).map (bitAt i))).2.1
  rw [hs.single n i hi] at hb
  have hD : 0 ≤ deficit d := le_trans (by positivity) hb
  let f := fun M => Real.log 2 + obsH (P n) bitAt n M - obsH (P n) bitAt n (insert i M)
  have hbase : ∀ M, deficit d ≤ f M := by
    intro M
    rw [← hs.single n i hi]
    exact obsH_insert (P n) bitAt M (bitAt i) (fun _ b => b) (fun _ => rfl)
  refine ⟨hD.trans (maskAvg_lower ht hu i f hbase), fun hk => ?_⟩
  let F := fun j => deficit (r (j+1))
  have he (j : ℕ) (hj : j < K) :
      F j = deficit (meanSign ((P n).map (fun x => bitAt i x ^^ bitAt (i-(j+1)) x))) := by
    unfold F
    rw [← hs.pair n i (j+1) hi (by omega), deficit_phase]
  have hm := maskAvg_pair ht hu hD i K hk f F hbase
    (fun j hj => (he j hj).trans_le (bool_deficit _).2.2)
    (fun j hj M hm => (he j hj).trans_le
      (obsH_pair (P n) bitAt (i := i) (j := i-(j+1)) (by omega : i-(j+1) < n) M hm))
  apply le_trans _ hm
  unfold pairCost F
  linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ 1-(K:ℝ)*t by linarith),
    show 0 ≤ (K:ℝ)*t*d^2 by positivity]

/-- Every limiting rate of these actual BEC block experiments obeys the
pair converse. Existence of the stationary rate is the separate Lemma 1. -/
theorem bec_pair (hs : Moments P d r) (ht : 0 ≤ t) (hu : t ≤ 1) (R : ℝ)
    (hr : Tendsto (fun n : ℕ => Real.log 2 * (bec t ht hu n).mutualInfo (P n) / n)
      atTop (𝓝 R)) (K : ℕ) (hK : K*t ≤ 1/2) :
    t*d^2/2 ≤ t*Real.log 2-R ∧
    (1-2*(K:ℝ)*t)*(t*d^2/2) + t^2*(∑ j ∈ range K, deficit (r (j+1))) -
      (K:ℝ)^2*t^3 ≤ t*Real.log 2-R := by
  have hlim (m : ℕ) (hm : m*t ≤ 1/2) : t*pairCost t d r m ≤ t*Real.log 2-R := by
    let c := t*pairCost t d r m
    have hl := tendsto_const_div_atTop_nhds_zero_nat ((m:ℝ)*c)
    have hleft : Tendsto (fun n : ℕ => c - (m:ℝ)*c/n) atTop (𝓝 c) := by
      simpa using (tendsto_const_nhds (x := c)).sub hl
    apply le_of_tendsto_of_tendsto hleft ((tendsto_const_nhds (x := t*Real.log 2)).sub hr)
    filter_upwards [eventually_ge_atTop m, eventually_gt_atTop 0] with n hn hp
    have hb := bec_block hs ht hu n m hm
    rw [Nat.cast_sub hn] at hb
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hp
    dsimp only [c]
    field_simp
    linarith only [hb]
  constructor
  · have hb := hlim 0 (by simp)
    simp [pairCost] at hb
    linarith only [hb]
  · have hb := hlim K hK
    unfold pairCost at hb
    linarith only [hb]

/-- Lemma 4 (BEC), including all stationary legal sources as a special case. -/
theorem stationary_bec_pair (S : StationaryInput) (ht : 0 ≤ t) (hu : t ≤ 1) (R : ℝ)
    (hr : Tendsto (fun n : ℕ => Real.log 2 * (bec t ht hu n).mutualInfo (S.law n) / n)
      atTop (𝓝 R)) (K : ℕ) (hK : K*t ≤ 1/2) :
    t*S.bias^2/2 ≤ t*Real.log 2-R ∧
    (1-2*(K:ℝ)*t)*(t*S.bias^2/2) + t^2*(∑ j ∈ range K, deficit (S.r (j+1))) -
      (K:ℝ)^2*t^3 ≤ t*Real.log 2-R :=
  bec_pair S.moments ht hu R hr K hK

end
run_cmd do
  for result in #[``deficit_phase, ``accumulate, ``bec_block, ``bec_pair,
      ``StationaryInput.moments, ``stationary_bec_pair] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
