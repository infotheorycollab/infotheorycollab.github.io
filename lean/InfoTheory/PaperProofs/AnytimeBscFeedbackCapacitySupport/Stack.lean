import InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport.Moment

/-!
A per-use version of the stack argument. The certificate at an unfinished
round is a conditional moment including the next stack change. This avoids
having to define random stopping times on an infinite product space.
-/
namespace InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport
open InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport
noncomputable section

/-- The state is the receiver's public state, reconstructed from the output
history by both terminals. The private input to a transmission is just the
currently available finite prefix. -/
structure Machine (R : ℝ) (X : Type*) where
  initial : X
  step : ℕ → X → Bool → X
  send : (t : ℕ) → X → (Fin (bitsAvailable R (t+1)) → Bool) → Bool
  readout : X → ℕ → Bool

variable {R : ℝ} {X : Type*}

def Machine.state (m : Machine R X) : (t : ℕ) → (Fin t → Bool) → X
  | 0, _ => m.initial
  | n+1, y => m.step n (m.state n (Fin.init y)) (y (Fin.last n))

def Machine.code (m : Machine R X) : AnytimeFeedbackCode R where
  enc t b y := m.send t (m.state t y) b
  dec t y i := m.readout (m.state t y) i.val

lemma Machine.state_snoc (m : Machine R X) (t : ℕ) (y : Fin t → Bool) (a : Bool) :
    m.state (t+1) (Fin.snoc y a) = m.step t (m.state t y) a := by
  rw [Machine.state, Fin.snoc_last, Fin.init_snoc]

/-- Uniform Lyapunov criterion for the operational simultaneous-prefix event. -/
theorem Machine.achieve (m : Machine R X) {q θ : ℝ} (hq : 0 < q) (hq1 : q < 1/2)
    (hR : 0 < R) (hθ : 0 < θ)
    (I : ℕ → X → Prop) (hi : I 0 m.initial)
    (hnext : ∀ t x a, I t x → I (t+1) (m.step t x a))
    (V : (ℕ → Bool) → ℕ → X → ℝ)
    (vpos : ∀ b t x, I t x → 0 ≤ V b t x)
    (herror : ∀ b t x, I t x → ∀ i : ℕ, 1 ≤ i → arrivalTime R i ≤ t →
      (∃ j : Fin (bitsAvailable R t), j.val < i ∧ m.readout x j.val ≠ b j.val) →
      (2 : ℝ)^(θ * ((t - arrivalTime R i : ℕ) : ℝ)) ≤ V b t x)
    {r B D : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hinit : ∀ b, V b 0 m.initial ≤ D)
    (hstep : ∀ b t x, I t x →
      let a := m.send t x (streamPrefix b (bitsAvailable R (t+1)))
      (1-q) * V b (t+1) (m.step t x a) + q * V b (t+1) (m.step t x (!a)) ≤
      r * V b t x + B) :
    IsAnytimeAchievableIndivPrefix q R θ := by
  let K := max D (B/(1-r))
  have hK : 0 ≤ K := hD.trans (le_max_left _ _)
  have hKB : r*K+B ≤ K := by
    have h := (div_le_iff₀ (sub_pos.mpr hr1)).mp (show B/(1-r) ≤ K from le_max_right _ _)
    linarith
  have inv : ∀ t y, I t (m.state t y) := by
    intro t
    induction t with
    | zero => exact fun _ => hi
    | succ n ih => exact fun y => hnext _ _ _ (ih (Fin.init y))
  refine ⟨hR, hθ, m.code, K, hK, fun b i t hi' ht => ?_⟩
  let P := anytimeBscProb q m.code b
  have hp (n y) : 0 ≤ P n y := anytimeBscProb_nonneg hq.le (by linarith) _ _ _ _
  have hev : ∀ n, (∑ y : Fin n → Bool, P n y * V b n (m.state n y)) ≤ K := by
    intro n
    induction n with
    | zero =>
      simpa [P, anytimeBscProb, Machine.state] using (hinit b).trans (show D ≤ K from le_max_left _ _)
    | succ n ih =>
      rw [sum_fin_succ_bool]
      calc
        _ ≤ ∑ y : Fin n → Bool, P n y * (r * V b n (m.state n y) + B) := by
          refine Finset.sum_le_sum fun y _ => ?_
          have hs := mul_le_mul_of_nonneg_left (hstep b n _ (inv n y)) (hp n y)
          unfold P
          rw [anytimeBscProb_snoc, anytimeBscProb_snoc, state_snoc, state_snoc]
          simp only [Machine.code] at hs ⊢
          unfold P at hs
          rcases Bool.eq_false_or_eq_true (m.send n (m.state n y) (streamPrefix b (bitsAvailable R (n+1)))) with h | h <;>
            simp only [Machine.code, h, Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false,
              ↓reduceIte] at hs ⊢ <;> linarith
        _ = r * (∑ y : Fin n → Bool, P n y * V b n (m.state n y)) + B := by
          have hone : ∑ y, P n y = 1 := sum_anytimeBscProb_eq_one q m.code b n
          simp_rw [mul_add, mul_left_comm (P n _) r]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hone, one_mul]
        _ ≤ K := (add_le_add_left (mul_le_mul_of_nonneg_left ih hr) B).trans hKB
  have h := hev t
  rw [neg_mul, Real.rpow_neg (by norm_num), ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  refine le_trans ?_ h
  rw [indivPrefixErrorProb, Finset.sum_mul]
  refine Finset.sum_le_sum fun y _ => ?_
  split_ifs with herr
  · exact mul_le_mul_of_nonneg_left (herror b t _ (inv t y) i hi' ht herr) (hp t y)
  · rw [zero_mul]
    exact mul_nonneg (hp t y) (vpos _ _ _ (inv t y))

abbrev Packet (k : ℕ) := Fin k → Bool
abbrev Frames (k : ℕ) := List (Packet k)

variable {k : ℕ}

def packetAt (k : ℕ) (b : ℕ → Bool) (j : ℕ) : Packet k :=
  fun i => b (k*j+i.val)

def clean (b : ℕ → Bool) : Frames k → Prop
  | [] => True
  | u :: st => clean b st ∧ u = packetAt k b st.length

def unpack : Frames k → ℕ → Bool
  | [], _ => false
  | u :: st, j =>
    if h : j-k*st.length < k ∧ k*st.length ≤ j then u ⟨_, h.1⟩ else unpack st j

open Classical in
def frameScore (A D : ℝ) (b : ℕ → Bool) : Frames k → ℝ
  | [] => 1
  | u :: st => frameScore A D b st * (if clean b (u::st) then A⁻¹ else D)

lemma unpack_clean (b : ℕ → Bool) (st : Frames k) (hc : clean b st) (j : ℕ)
    (hj : j < k*st.length) : unpack st j = b j := by
  induction st with
  | nil => simp at hj
  | cons u st ih =>
    rw [clean] at hc
    rw [unpack]
    simp only [List.length_cons, Nat.mul_succ] at hj
    split_ifs with h
    · rw [hc.2]
      simp only [packetAt, Nat.add_sub_of_le h.2]
    · exact ih hc.1 (by omega)

variable {A D : ℝ}

lemma score_pos (hA : 1 ≤ A) (hD : 1 ≤ D) (b : ℕ → Bool) (st : Frames k) :
    0 < frameScore A D b st := by
  induction st with
  | nil => norm_num [frameScore]
  | cons u st ih =>
    rw [frameScore]
    apply mul_pos ih
    split_ifs <;> linarith [inv_pos.mpr (by linarith : 0 < A)]

lemma score_clean (D : ℝ) (b : ℕ → Bool) (st : Frames k) (hc : clean b st) :
    frameScore A D b st = (A^st.length)⁻¹ := by
  induction st with
  | nil => simp [frameScore]
  | cons u st ih =>
    rw [frameScore, if_pos hc, ih (by rw [clean] at hc; exact hc.1),
      List.length_cons, pow_succ, mul_inv]

lemma score_error {θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) (hD : 1 ≤ D)
    (b : ℕ → Bool) (st : Frames k) (i j : ℕ) (hji : j < i) (hbad : unpack st j ≠ b j) :
    (2 : ℝ)^(-θ * (arrivalTime R i : ℝ)) ≤ frameScore ((2 : ℝ)^(θ*k/R)) D b st := by
  classical
  let a := (2 : ℝ)^(θ*k/R)
  have ha : 1 ≤ a := Real.one_le_rpow (by norm_num) (by positivity)
  have hbase (n : ℕ) (hn : k*n ≤ j) :
      (2 : ℝ)^(-θ * (arrivalTime R i : ℝ)) ≤ (a^n)⁻¹ := by
    have ht : (i : ℝ)/R ≤ (arrivalTime R i : ℝ) := Nat.le_ceil _
    have hj : (k : ℝ)*n ≤ (i : ℝ) := by exact_mod_cast hn.trans hji.le
    unfold a
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hl := (div_le_div_of_nonneg_right hj hR.le).trans ht
    rw [show θ * k / R * n = θ * (k * (n : ℝ) / R) by ring]
    nlinarith
  induction st with
  | nil => simpa [frameScore] using hbase 0 (by simp)
  | cons u st ih =>
    by_cases hc : clean b (u :: st)
    · rw [score_clean _ _ _ hc]
      exact hbase _ (le_of_not_gt fun h => hbad (unpack_clean b _ hc _ h))
    rw [frameScore, if_neg hc]
    refine le_trans ?_ (le_mul_of_one_le_right (score_pos ha hD _ _).le hD)
    by_cases h : k*st.length ≤ j
    · by_cases hc' : clean b st
      · rw [score_clean _ _ _ hc']
        exact hbase _ h
      have haux : (a^st.length)⁻¹ ≤ frameScore a D b st := by
        clear ih hbad hc hc' h
        induction st with
        | nil => simp [frameScore]
        | cons v xs ih' =>
          rw [frameScore, List.length_cons, pow_succ, mul_inv]
          exact mul_le_mul ih' (by split_ifs; exact le_rfl; exact
            (inv_le_one_of_one_le₀ ha).trans hD) (by positivity) (score_pos ha hD _ _).le
      exact (hbase _ h).trans haux
    · apply ih
      rw [unpack, dif_neg (fun hh => h hh.2)] at hbad
      exact hbad

abbrev Command (k : ℕ) := Option (Packet k)

/-- Receiver state within a round. A completed round returns a packet or POP. -/
structure Round (k : ℕ) (X : Type*) where
  initial : X
  send : X → Command k → Bool
  advance : X → Bool → X ⊕ Command k
  W : Command k → X → ℝ

open Classical in
def charge (A D : ℝ) (u v : Command k) : ℝ :=
  match v with
  | none => if u = none then D⁻¹ else A
  | some _ => if v = u then A⁻¹ else D

def Round.future (p : Round k X) (A D : ℝ) (u : Command k) (x : X) (a : Bool) : ℝ :=
  match p.advance x a with
  | .inl y => p.W u y
  | .inr v => charge A D u v

structure Round.Valid (p : Round k X) (q A D c η : ℝ) : Prop where
  lower : ∀ u x, c ≤ p.W u x
  reset : ∀ u, p.W u p.initial ≤ 1
  contract : ∀ u x,
    let a := p.send x u
    (1-q)*p.future A D u x a + q*p.future A D u x (!a) ≤ η * p.W u x

structure StackState (k : ℕ) (X : Type*) where
  frames : Frames k
  start : ℕ
  round : X

def StackState.ready (R : ℝ) (x : StackState k X) : Prop :=
  k*(x.frames.length+1) ≤ bitsAvailable R x.start

open Classical in
def StackState.command (R : ℝ) (x : StackState k X) (b : ℕ → Bool) : Command k :=
  if clean b x.frames then
    some (if x.ready R then packetAt k b x.frames.length else fun _ => false)
  else none

def StackState.idle (R : ℝ) (x : StackState k X) (b : ℕ → Bool) : Prop :=
  clean b x.frames ∧ ¬x.ready R

open Classical in
def StackState.adjust (R A : ℝ) (x : StackState k X) (b : ℕ → Bool) : ℝ :=
  if x.idle R b then A^2 else 1

open Classical in
def StackState.edit (R : ℝ) (x : StackState k X) : Command k → Frames k
  | none => x.frames.tail
  | some v => if x.ready R then v :: x.frames else x.frames

def Round.machine (p : Round k X) (R : ℝ) : Machine R (StackState k X) where
  initial := ⟨[],0,p.initial⟩
  step t x a :=
    match p.advance x.round a with
    | .inl y => {x with round := y}
    | .inr v => ⟨x.edit R v, t+1, p.initial⟩
  send t x b := p.send x.round (x.command R (fun i => if h : i < bitsAvailable R (t+1) then b ⟨i,h⟩ else false))
  readout x := unpack x.frames

def StackState.valid (R : ℝ) (t : ℕ) (x : StackState k X) : Prop :=
  x.start ≤ t ∧ k*x.frames.length ≤ bitsAvailable R x.start

lemma Round.valid_step (p : Round k X) (hR : 0 < R)
    (t : ℕ) (x : StackState k X) (a : Bool) (h : x.valid R t) :
    ((p.machine R).step t x a).valid R (t+1) := by
  classical
  have hm := bitsAvailable_mono hR.le (h.1.trans (Nat.le_succ t))
  simp only [machine]
  split
  · exact ⟨h.1.trans (Nat.le_succ _), h.2⟩
  · rename_i v hv
    refine ⟨le_rfl, le_trans ?_ hm⟩
    cases v with
    | none =>
      simp only [StackState.edit, List.length_tail]
      exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans h.2
    | some v =>
      unfold StackState.edit
      split_ifs with hr
      · exact hr
      · exact h.2

private lemma clean_congr {b b' : ℕ → Bool} (st : Frames k)
    (h : ∀ i, i < k*st.length → b i = b' i) : clean b st ↔ clean b' st := by
  induction st with
  | nil => simp [clean]
  | cons v st ih =>
    simp only [List.length_cons, Nat.mul_succ] at h
    have he : packetAt k b st.length = packetAt k b' st.length := by
      ext i
      exact h _ (Nat.add_lt_add_left i.isLt _)
    rw [clean, clean, ih (fun i hi => h i (by omega)), he]

lemma Round.send_eq (p : Round k X) (hR : 0 < R) (b : ℕ → Bool) (t : ℕ)
    (x : StackState k X) (hv : x.valid R t) :
    (p.machine R).send t x (streamPrefix b (bitsAvailable R (t+1))) =
      p.send x.round (x.command R b) := by
  classical
  let b' := fun i => if _ : i < bitsAvailable R (t+1) then b i else false
  have hm := bitsAvailable_mono hR.le (hv.1.trans (Nat.le_succ t))
  have hh (i) (hi : i < bitsAvailable R (t+1)) : b' i = b i := by simp [b',hi]
  have hc := clean_congr (b := b') (b' := b) x.frames
    (fun i hi => hh i (hi.trans_le (hv.2.trans hm)))
  change p.send _ (x.command R b') = _
  unfold StackState.command
  rw [hc]
  by_cases hr : x.ready R
  · have he : packetAt k b' x.frames.length = packetAt k b x.frames.length := by
      ext i
      refine hh _ (lt_of_lt_of_le ?_ (le_trans hr hm))
      rw [Nat.mul_succ]
      omega
    rw [he]
  · simp [hr]

lemma frame_edit (hA : 1 ≤ A) (hD : 1 ≤ D) (R : ℝ) (x : StackState k X)
    (b : ℕ → Bool) (v : Command k) :
    frameScore A D b (x.edit R v) ≤
      frameScore A D b x.frames * x.adjust R A b * charge A D (x.command R b) v := by
  classical
  have ha : 0 < A := by linarith
  have hd : 0 < D := by linarith
  have hsc := score_pos hA hD b x.frames
  have had : 1 ≤ x.adjust R A b := by
    unfold StackState.adjust
    split_ifs <;> nlinarith
  have h0 := le_mul_of_one_le_right hsc.le had
  cases v with
  | none =>
    refine le_trans (b := frameScore A D b x.frames * charge A D (x.command R b) none) ?_
      (mul_le_mul_of_nonneg_right h0 (by unfold charge; split_ifs <;> positivity))
    unfold StackState.edit charge StackState.command
    cases he : x.frames with
    | nil => simp [clean, frameScore, hA]
    | cons u st =>
      rw [List.tail_cons, frameScore]
      by_cases hc : clean b (u::st)
      · simp [hc, mul_assoc, ha.ne']
      · simp [hc, mul_assoc, hd.ne']
  | some v =>
    by_cases hr : x.ready R
    · have he : (some v : Command k) = x.command R b ↔ clean b (v :: x.frames) := by
        unfold StackState.command; rw [if_pos hr, clean]
        split_ifs <;> simp_all
      rw [StackState.edit, if_pos hr, frameScore, charge]
      simp only [he]
      exact mul_le_mul_of_nonneg_right h0 (by split_ifs <;> positivity)
    · rw [StackState.edit, if_neg hr, charge]
      split_ifs with he
      · have hc : clean b x.frames := by
          by_contra h
          simp [StackState.command,h] at he
        rw [StackState.adjust, if_pos (show x.idle R b from ⟨hc,hr⟩), mul_assoc,
          show A^2*A⁻¹ = A by field_simp]
        exact le_mul_of_one_le_right hsc.le hA
      exact h0.trans (le_mul_of_one_le_right (hsc.le.trans h0) hD)

/-- A round with geometric drift yields a code. The pending round depends
only on bits available at its start. No new data are committed on a
push that started before the corresponding packet arrived. -/
theorem Round.achieve {q θ c η : ℝ} (p : Round k X)
    (hq : 0 < q) (hq1 : q < 1/2) (hR : 0 < R) (hθ : 0 < θ)
    (hD : 1 ≤ D) (hc : 0 < c) (hη : 0 ≤ η) (hdrift : (2 : ℝ)^θ*η < 1)
    (hp : p.Valid q ((2 : ℝ)^(θ*k/R)) D c η) :
    IsAnytimeAchievableIndivPrefix q R θ := by
  classical
  let A := (2 : ℝ)^(θ*k/R)
  have hA : 1 ≤ A := Real.one_le_rpow (by norm_num) (by positivity)
  have ha : 0 < A := by linarith
  let B := A^3/c
  have hB : 0 < B := by unfold B; positivity
  let T := fun t : ℕ => (2 : ℝ)^(θ*(t : ℝ))
  have ht (t : ℕ) : 0 < T t := by unfold T; positivity
  let Z := fun (b : ℕ → Bool) t (x : StackState k X) =>
    T t * frameScore A D b x.frames * x.adjust R A b / c
  let V := fun b t x => Z b t x * p.W (x.command R b) x.round
  have had (b) (x : StackState k X) : 1 ≤ x.adjust R A b := by
    unfold StackState.adjust
    split_ifs <;> nlinarith
  have hz (b t x) : 0 ≤ Z b t x :=
    div_nonneg (mul_nonneg (mul_nonneg (ht _).le (score_pos hA hD _ _).le)
      (zero_le_one.trans (had _ _))) hc.le
  have hreset (b t st) :
      V b t ⟨st,t,p.initial⟩ ≤ T t * frameScore A D b st / c + B := by
    let x : StackState k X := ⟨st,t,p.initial⟩
    refine (mul_le_of_le_one_right (hz b t x) (hp.reset _)).trans ?_
    by_cases hi : x.idle R b
    · have htc : T t * frameScore A D b st ≤ A := by
        rw [score_clean _ _ _ hi.1, ← div_eq_mul_inv, div_le_iff₀ (by positivity),
          ← pow_succ']
        have hlt : R * (t : ℝ) < (k : ℝ)*(st.length+1 : ℕ) := by
          have hn : bitsAvailable R t < k*(st.length+1) := lt_of_not_ge hi.2
          have hr := (Nat.floor_lt (by positivity : 0 ≤ R*(t : ℝ))).mp hn
          push_cast at hr ⊢
          exact hr
        unfold T A
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        rw [div_mul_eq_mul_div, le_div_iff₀ hR]
        linarith [mul_lt_mul_of_pos_left hlt hθ]
      have hu : Z b t x ≤ B := by
        unfold Z B
        rw [StackState.adjust, if_pos hi]
        exact div_le_div_of_nonneg_right (by
          change T t * frameScore A D b st * A^2 ≤ A^3
          nlinarith [mul_le_mul_of_nonneg_right htc (sq_nonneg A)]) hc.le
      exact hu.trans (le_add_of_nonneg_left (div_nonneg
        (mul_nonneg (ht _).le (score_pos hA hD _ _).le) hc.le))
    · unfold Z
      rw [StackState.adjust, if_neg hi, mul_one]
      exact le_add_of_nonneg_right hB.le
  refine (p.machine R).achieve hq hq1 hR hθ (StackState.valid R)
    ⟨le_rfl,by simp [machine]⟩ (p.valid_step hR) V
    (fun b t x _ => mul_nonneg (hz _ _ _) (hc.le.trans (hp.lower _ _)))
    ?_ (mul_nonneg (by positivity) hη) hdrift hB.le
    (show 0 ≤ 1/c+B by positivity) ?_ ?_
  · intro b t x _ i _ hi herr
    obtain ⟨j, hj, hbad⟩ := herr
    have he := score_error hR hθ hD b x.frames i j.val hj hbad
    have he' : (2 : ℝ)^(θ*((t-arrivalTime R i : ℕ) : ℝ)) ≤
        T t * frameScore A D b x.frames := by
      rw [Nat.cast_sub hi, show θ*((t : ℝ)-arrivalTime R i) =
        θ*t + -θ*arrivalTime R i by ring, Real.rpow_add (by norm_num)]
      exact mul_le_mul_of_nonneg_left he (ht _).le
    refine he'.trans ?_
    have hx := (le_mul_of_one_le_right
      (mul_nonneg (ht t).le (score_pos hA hD b x.frames).le) (had b x))
    refine hx.trans (le_trans (b := Z b t x * c) ?_
      (mul_le_mul_of_nonneg_left (hp.lower _ _) (hz _ _ _)))
    unfold Z
    rw [div_mul_cancel₀ _ hc.ne']
  · intro b
    simpa [machine, T, frameScore] using hreset b 0 []
  · intro b t x h
    rw [p.send_eq hR b t x h]
    let u := x.command R b
    let a := p.send x.round u
    have hstep (bit : Bool) :
        V b (t+1) ((p.machine R).step t x bit) ≤
        Z b (t+1) x * p.future A D u x.round bit + B := by
      unfold Round.future
      simp only [machine]
      split
      · exact le_add_of_nonneg_right hB.le
      · rename_i v he
        refine (hreset b (t+1) (x.edit R v)).trans (add_le_add_left ?_ B)
        unfold Z
        rw [div_mul_eq_mul_div, mul_assoc (T _), mul_assoc (T _)]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (frame_edit hA hD R x b v) (ht _).le) hc.le
    have hrec : Z b (t+1) x = (2 : ℝ)^θ * Z b t x := by
      unfold Z T
      rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.rpow_add (by norm_num)]
      ring
    have he := mul_le_mul_of_nonneg_left (hp.contract u x.round) (hz b (t+1) x)
    change (1-q) * V b (t+1) ((p.machine R).step t x a) +
      q * V b (t+1) ((p.machine R).step t x (!a)) ≤
      (2 : ℝ)^θ * η * (Z b t x * p.W u x.round) + B
    have h1 := mul_le_mul_of_nonneg_left (hstep a) (by linarith : 0 ≤ 1-q)
    have h2 := mul_le_mul_of_nonneg_left (hstep (!a)) hq.le
    change Z b (t+1) x * ((1-q)*p.future A D u x.round a +
      q*p.future A D u x.round (!a)) ≤ Z b (t+1) x * (η * p.W u x.round) at he
    rw [hrec] at h1 h2 he
    linarith only [h1,h2,he]

end
end InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport
