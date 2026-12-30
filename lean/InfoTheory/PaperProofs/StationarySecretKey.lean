import InfoTheory.PaperProofs.StationarySecretKeySupport.Batch
import InfoTheory.PaperProofs.StationarySecretKeySupport.Discussion
import InfoTheory.PaperProofs.StationarySecretKeySupport.Criteria
import InfoTheory.PaperProofs.StationarySecretKeySupport.Padding

/-!
# Stationary characterization of multiterminal secret-key capacity

The two coding constructions used by the entropy reduction are theorems
in this development. The entry point `secret_key_capacity` takes only a
finite source, including the active set and a reference in that set.

The model in this PR is a proposed formal statement. The catalog has no
frozen statement for this problem. The stationary auxiliary alphabets are
finite and have no prescribed cardinality bound.
-/

open InfoTheory InfoTheory.Bridge
noncomputable section
namespace InfoTheory.PaperProofs.StationarySecretKey

variable {J : Source} {R R' : ℝ} {n : ℕ}

/-- Pay a fixed overhead using a finite repetition count. -/
theorem amortize (cost gap : ℝ) (h : 0 < gap) :
    ∃ b : ℕ, 0 < b ∧ cost < (b : ℝ) * gap := by
  obtain ⟨b,hb⟩ := exists_nat_gt (max 0 (cost / gap))
  refine ⟨b, ?_, (div_lt_iff₀ h).mp ((le_max_right _ _).trans_lt hb)⟩
  exact_mod_cast ((le_max_left _ _).trans_lt hb : (0 : ℝ) < b)

/-- A stationary strict inequality yields a single finite run with a strict
margin after the public initialization, simultaneously at all active sites. -/
theorem run_witness {T : Type} [Fintype T] (D : Scheme J T) (s : Stationary (machine D))
    (hv : ∀ i ∈ J.active, R < valueAt D i) :
    ∃ R' > R, ∃ r : ℕ, 0 < r ∧ ∀ i ∈ J.active, (r : ℝ) * R' <
      HC (pathLaw (machine D) r) (keys (machine D) r) (origin r ⊙ observations (machine D) r) -
      HC (pathLaw (machine D) r) (keys (machine D) r) (history (machine D) (coord D i) r) := by
  obtain ⟨a,ha,m⟩ := J.active.exists_min_image (valueAt D) ⟨J.ref,J.href⟩
  obtain ⟨R',hr,hr'⟩ := exists_between (hv a ha)
  obtain ⟨r,rp,rr⟩ := amortize (initialCost (machine D)) _ (sub_pos.mpr hr')
  refine ⟨R',hr,r,rp,?_⟩
  intro i hi
  have t := mul_le_mul_of_nonneg_left (m i hi) (by positivity : (0 : ℝ) ≤ r)
  refine lt_of_lt_of_le ?_ (block_bound _ s (coord D i) r)
  unfold valueAt at t rr
  linarith only [t,rr]

theorem direct (coding : FiniteRunCoding J) (hr : 0 ≤ R) (h : strictStationary J R) :
    ∃ R' > R, Achievable J R' := by
  obtain ⟨T,ft,D,s,hv⟩ := h
  obtain ⟨v,hv',r,rp,w⟩ := run_witness D s hv
  exact ⟨v,hv',coding T D r rp v (hr.trans_lt hv') w⟩

theorem slack (h : 0 ≤ R') (hr : R < R') :
    ∃ δ : ℝ, 0 < δ ∧ 0 ≤ 1 - 3 * δ ∧ R < (1 - 3 * δ) * (R' - δ) := by
  have hp : 0 < 1 + 3 * R' := by linarith
  obtain ⟨δ,hd,ht⟩ := exists_between
    (show (0 : ℝ) < min (1/3) ((R' - R) / (1 + 3 * R')) from
      lt_min (by norm_num) (div_pos (sub_pos.mpr hr) hp))
  have a := ht.trans_le (min_le_left _ _)
  have b := (lt_div_iff₀ hp).mp (ht.trans_le (min_le_right _ _))
  exact ⟨δ,hd,by linarith only [a],by linarith only [b,sq_nonneg δ]⟩

/-- No growth assumption on the key alphabet and no hypothesis that the ideal
target is output by the reference terminal. -/
theorem block_witness (hr : R < R') (h : Achievable J R') :
    ∃ n : ℕ, 0 < n ∧ ∃ B : Block J n, ∀ i ∈ J.active, (n : ℝ) * R < blockGap B i := by
  obtain ⟨δ,hd,hd',ht⟩ := slack h.1 hr
  obtain ⟨N,hN⟩ := h.2 δ hd
  obtain ⟨k,hk,hcost⟩ := amortize (δ+3) _ (sub_pos.mpr ht)
  let n := max N k
  have hkn : k ≤ n := le_max_right _ _
  obtain ⟨B,hb⟩ := hN n (le_max_left _ _)
  refine ⟨n,hk.trans_le hkn,B,?_⟩
  intro i hi
  have hmul := mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ n by exact_mod_cast hkn)
    (sub_pos.mpr ht).le
  have hrate := mul_le_mul_of_nonneg_left hb.1 hd'
  refine lt_of_lt_of_le ?_ (good_gap B hb i hi)
  linarith only [hcost,hmul,hrate]

/-- In a batch, public slots also produce fresh wiretap samples. Their
independence, as well as that of the reset tick, is used explicitly. -/
theorem batch_bound (implementation : BatchImplementation J) (hn : 0 < n)
    (B : Block J n) (b : ℕ) (hb : 0 < b) :
    ∃ D : Scheme J (Fin b → Fin B.k), Stationary (machine D) ∧
      ∀ i ∈ J.active, (b : ℝ) * blockGap B i ≤
      ((n : ℝ) * b + B.rounds + 1) * valueAt D i := by
  obtain ⟨D,c,hp,he,hs,hd⟩ := implementation n hn B b hb
  refine ⟨D,cycle_stationary c,?_⟩
  intro i hi
  obtain ⟨clk,dec⟩ := hd i hi
  have t := cycle_bound c (coord D i) clk _ hs _ dec
  rw [hp,he,HC_independent,HC_old,copies_HC,copies_HC,Fintype.card_fin] at t
  push_cast at t
  rw [blockGap, mul_sub]
  exact t

theorem converse (implementation : BatchImplementation J) (hr : R < R') (h : Achievable J R') :
    strictStationary J R := by
  obtain ⟨n,hn,B,hg⟩ := block_witness hr h
  obtain ⟨a,ha,m⟩ := J.active.exists_min_image (blockGap B) ⟨J.ref,J.href⟩
  obtain ⟨b,hb,ht⟩ := amortize (((B.rounds : ℝ)+1)*R) _ (sub_pos.mpr (hg a ha))
  obtain ⟨D,s,bd⟩ := batch_bound implementation hn B b hb
  refine ⟨_,inferInstance,D,s,?_⟩
  intro i hi
  have u := mul_le_mul_of_nonneg_left (m i hi) (by positivity : (0 : ℝ) ≤ b)
  have p : 0 < (n : ℝ) * b + B.rounds + 1 := by positivity
  apply lt_of_mul_lt_mul_left _ p.le
  linarith only [ht,u,bd i hi]

/-- Combine two finite constructions. Both are supplied below. -/
theorem capacity_reduction (coding : FiniteRunCoding J) (implementation : BatchImplementation J) :
    CapacityFormula J := by
  intro R hr
  constructor
  · rintro ⟨v,hv,h⟩
    exact converse implementation hv h
  · exact direct coding hr


/-- All nonnegative strict cuts, including zero. -/
theorem stationary_capacity (J : Source) : CapacityFormula J :=
  capacity_reduction (finite_coding J) (implement_batch J)

/-- The objective is the minimum of the individual advantages. -/
def score {T : Type} [Fintype T] (D : Scheme J T) : ℝ :=
  J.active.inf' ⟨J.ref,J.href⟩ (valueAt D)

def stationaryValues (J : Source) : Set ℝ :=
  {v | ∃ (T : Type) (_ : Fintype T) (D : Scheme J T), Stationary (machine D) ∧ v = score D}

def operationalRates (J : Source) : Set ℝ := {R | Operational J R}

def capacity (J : Source) : ℝ := sSup (operationalRates J)
def stationarySup (J : Source) : ℝ := sSup (stationaryValues J)

/-- The zero score comes from a feasible one-state choice. -/
def constantScheme (J : Source) : Scheme J Unit where
  s := 1
  e := 1
  r := 1
  f := 1
  init := ProbDist.uniform
  coins _ := ProbDist.uniform
  send _ _ := 0
  readout _ := ()
  next _ _ _ _ _ := 0
  retain _ _ _ := 0

theorem zero_stationary (J : Source) : (0:ℝ) ∈ stationaryValues J := by
  let D := constantScheme J
  let M := machine D
  have : Subsingleton (Vec J D.s) := inferInstanceAs (Subsingleton (Vec J 1))
  have : Subsingleton (Fin D.e) := inferInstanceAs (Subsingleton (Fin 1))
  have h : (newS M ⊙ newE M) = Prod.fst := funext fun _ => Subsingleton.elim _ _
  refine ⟨Unit,inferInstance,D,?_,?_⟩
  · change (law M).map (newS M ⊙ newE M) = M.init
    rw [h,law,push_fst]
  · have e (i : Fin J.m) : valueAt D i = 0 := by
      unfold valueAt gain price initialCost
      rw [HC_zero _ (fun _ _ _ => Subsingleton.elim _ _),
          HC_zero _ (fun _ _ _ => Subsingleton.elim _ _),
          HC_zero _ (fun _ _ _ => Subsingleton.elim _ _)]
      ring
    unfold score
    exact le_antisymm (Finset.le_inf' _ _ fun i _ => (e i).ge)
      ((Finset.inf'_le _ J.href).trans (e _).le)

theorem zero_operational (J : Source) : (0:ℝ) ∈ operationalRates J :=
  of_achievable (zero_achievable J)

theorem rate_ceiling (h : Operational J R) : R ≤ shannonEntropy J.P := by
  by_contra! g
  obtain ⟨n,hn,B,hb⟩ := block_witness g (of_operational h)
  obtain ⟨i,hi,ne⟩ := Finset.exists_mem_ne J.two J.ref
  exact (hb i hi).not_ge (gap_bound B i ne)

/-- Every strict upper tail is nonempty on one side exactly when it is
nonempty on the other. Valid even for negative thresholds. -/
theorem tails_iff (J : Source) (R : ℝ) :
    (∃ v ∈ operationalRates J, R < v) ↔ (∃ v ∈ stationaryValues J, R < v) := by
  by_cases hr : 0 ≤ R
  · constructor
    · rintro ⟨v,hv,h⟩
      obtain ⟨T,ft,D,s,g⟩ := (stationary_capacity J R hr).mp ⟨v,h,of_operational hv⟩
      exact ⟨score D,⟨T,ft,D,s,rfl⟩,(Finset.lt_inf'_iff _).mpr g⟩
    · rintro ⟨v,⟨T,ft,D,s,rfl⟩,h⟩
      obtain ⟨v,hv,g⟩ := (stationary_capacity J R hr).mpr
        ⟨T,ft,D,s,(Finset.lt_inf'_iff _).mp h⟩
      exact ⟨v,of_achievable g,hv⟩
  · exact iff_of_true ⟨0,zero_operational J,lt_of_not_ge hr⟩
      ⟨0,zero_stationary J,lt_of_not_ge hr⟩

theorem upper_iff (J : Source) (u : ℝ) :
    u ∈ upperBounds (operationalRates J) ↔ u ∈ upperBounds (stationaryValues J) := by
  have e := not_congr (tails_iff J u)
  simpa only [upperBounds,Set.mem_ofPred_eq,not_exists,not_and,not_lt] using e

theorem rates_bounded (J : Source) : BddAbove (operationalRates J) :=
  ⟨shannonEntropy J.P,fun _ h => rate_ceiling h⟩

theorem scores_bounded (J : Source) : BddAbove (stationaryValues J) :=
  ⟨shannonEntropy J.P,(upper_iff J _).mp (fun _ h => rate_ceiling h)⟩

/-- Main equality of real suprema. Both sets are nonempty and bounded. -/
theorem capacity_eq (J : Source) : capacity J = stationarySup J := by
  apply le_antisymm
  · exact csSup_le ⟨0,zero_operational J⟩ ((upper_iff J _).mpr fun _ h =>
      le_csSup (scores_bounded J) h)
  · exact csSup_le ⟨0,zero_stationary J⟩ ((upper_iff J _).mp fun _ h =>
      le_csSup (rates_bounded J) h)

/-- Closure at the operational endpoint. The stationary supremum need not
be attained by a finite choice. -/
theorem operational_region (J : Source) (R : ℝ) :
    Operational J R ↔ 0 ≤ R ∧ R ≤ stationarySup J := by
  rw [← capacity_eq]
  constructor
  · exact fun h => ⟨h.1,le_csSup (rates_bounded J) (show R ∈ operationalRates J from h)⟩
  · rintro ⟨hr,hu⟩
    apply of_achievable
    refine ⟨hr,fun δ hd => ?_⟩
    have h : R - δ/2 < sSup (operationalRates J) := (sub_lt_self R (half_pos hd)).trans_le hu
    obtain ⟨v,hv,e⟩ := exists_lt_of_lt_csSup ⟨0,zero_operational J⟩ h
    obtain ⟨N,g⟩ := (of_operational hv).2 (δ/2) (half_pos hd)
    refine ⟨N,fun n hn => ?_⟩
    obtain ⟨B,r,s,d⟩ := g n hn
    refine ⟨B,?_,s.trans (half_le_self hd.le),fun i hi => (d i hi).trans (half_le_self hd.le)⟩
    exact (mul_le_mul_of_nonneg_left (by linarith only [e] : R-δ ≤ v-δ/2)
      (Nat.cast_nonneg n)).trans r

/-- One common finite size for local states, the observer state, local seeds,
each public packet and the emission. It can depend on the choice of law. -/
def oneStepValues (J : Source) : Set ℝ :=
  {v | ∃ (N : ℕ), 0 < N ∧ ∃ D : Scheme J (Fin N),
    D.s = N ∧ D.e = N ∧ D.r = N ∧ D.f = N ∧ Stationary (machine D) ∧
    v = J.active.inf' ⟨J.ref,J.href⟩ (valueAt D)}

theorem same_scores (J : Source) : stationaryValues J = oneStepValues J := by
  ext v
  constructor
  · rintro ⟨T,ft,D,h,rfl⟩
    obtain ⟨N,hN,⟨P⟩⟩ := pads_exist D
    refine ⟨N,hN,padded D P,rfl,rfl,rfl,rfl,stationary_pad D P h,?_⟩
    rw [funext (value_pad D P)]
    rfl
  · rintro ⟨N,_,D,_,_,_,_,s,rfl⟩
    exact ⟨Fin N,inferInstance,D,s,rfl⟩

open Filter Topology

/-- End-to-end statement. The left side uses a sequence of actual protocols
and the four criteria in the question. The right side has one fresh source
letter and no protocol or blocklength parameter. It gives no effective upper
bound on the common auxiliary alphabet size. -/
theorem secret_key_capacity (J : Source) :
    sSup {R : ℝ | 0 ≤ R ∧ ∃ Q : ∀ n, Block J n,
      Tendsto (fun n => jointError (Q n)) atTop (𝓝 0) ∧
      Tendsto (fun n => wireInfo (Q n)) atTop (𝓝 0) ∧
      Tendsto (fun n => uniformity (Q n)) atTop (𝓝 0) ∧
      R ≤ liminf (fun n => keyRate (Q n)) atTop} =
    sSup {v : ℝ | ∃ N : ℕ, 0 < N ∧ ∃ D : Scheme J (Fin N),
      D.s = N ∧ D.e = N ∧ D.r = N ∧ D.f = N ∧
      (law (machine D)).map (newS (machine D) ⊙ newE (machine D)) = D.init ∧
      v = J.active.inf' ⟨J.ref,J.href⟩
        (fun i => gain (machine D) - price (machine D) (coord D i))} := by
  change capacity J = sSup (oneStepValues J)
  rw [← same_scores]
  exact capacity_eq J

run_cmd do
  for result in #[``amortize,
      ``run_witness,
      ``direct,
      ``slack,
      ``block_witness,
      ``batch_bound,
      ``converse,
      ``capacity_reduction,
      ``stationary_capacity,
      ``zero_stationary,
      ``zero_operational,
      ``rate_ceiling,
      ``tails_iff,
      ``upper_iff,
      ``rates_bounded,
      ``scores_bounded,
      ``capacity_eq,
      ``operational_region,
      ``same_scores,
      ``secret_key_capacity] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.StationarySecretKey
