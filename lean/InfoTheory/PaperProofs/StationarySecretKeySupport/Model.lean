import InfoTheory.PaperProofs.StationarySecretKeySupport.Blocks

/-!
# A proposed model for multiterminal secret key capacity

This file does not define or modify a catalog statement. It gives a finite
operational model and a stationary variational family for the accompanying
attempt. All alphabets can be padded. A public round is a vector of simultaneous
messages computed from the preceding rounds. In particular, one speaker at
a time with silent slots is allowed. The ideal key is an arbitrary joint
extension, inaccessible to every encoder and decoder.
-/

open InfoTheory InfoTheory.Bridge
noncomputable section
namespace InfoTheory.PaperProofs.StationarySecretKey

structure Source where
  m : ℕ
  terminals : 3 ≤ m
  x : Fin m → ℕ
  z : ℕ
  P : ProbDist (((i : Fin m) → Fin (x i)) × Fin z)
  active : Finset (Fin m)
  two : 2 ≤ active.card
  ref : Fin m
  href : ref ∈ active

abbrev Letter (J : Source) := ((i : Fin J.m) → Fin (J.x i)) × Fin J.z
abbrev Vec (J : Source) (k : ℕ) := Fin J.m → Fin k
abbrev Trials (J : Source) (n r k : ℕ) := ((Fin n → Letter J) × Vec J r) × Fin k

/-- The target is the last coordinate of `trial`. Its joint law is free
subject to the exact product marginal on samples and local seeds. -/
structure Block (J : Source) (n : ℕ) where
  r : ℕ
  k : ℕ
  f : ℕ
  hk : 0 < k
  rounds : ℕ
  coins : Fin J.m → ProbDist (Fin r)
  send : (t : ℕ) → (i : Fin J.m) → (Fin n → Fin (J.x i)) → Fin r →
    (Fin t → Vec J f) → Fin f
  decode : (i : Fin J.m) → (Fin n → Fin (J.x i)) → Fin r →
    (Fin rounds → Vec J f) → Fin k
  trial : ProbDist (Trials J n r k)
  marginal : trial.map Prod.fst = (iidDist J.P n).prod (piProdDist coins)

variable {J : Source} {n : ℕ} (B : Block J n)
abbrev Sample := Trials J n B.r B.k

def data (i : Fin J.m) (w : Sample B) : Fin n → Fin (J.x i) := fun j => (w.1.1 j).1 i

def transcript (w : Sample B) : (t : ℕ) → Fin t → Vec J B.f
  | 0 => fun j => Fin.elim0 j
  | t+1 =>
    let past := transcript w t
    let current := fun i => B.send t i (data B i w) (w.1.2 i) past
    fun j => if h : j.val < t then past ⟨j.val,h⟩ else current

def estimate (i : Fin J.m) (w : Sample B) : Fin B.k :=
  B.decode i (data B i w) (w.1.2 i) (transcript B w B.rounds)

def eve (w : Sample B) : (Fin n → Fin J.z) × (Fin B.rounds → Vec J B.f) :=
  (fun j => (w.1.1 j).2, transcript B w B.rounds)

/-- Strong secrecy and uniformity use one unnormalized deficit. Agreement is
per-terminal, equivalent to simultaneous agreement for fixed finite `J`. -/
def Good (R δ : ℝ) : Prop :=
  (n : ℝ) * (R - δ) ≤ log2 B.k ∧
  log2 B.k - HC B.trial Prod.snd (eve B) ≤ δ ∧
  ∀ i ∈ J.active, err B.trial Prod.snd (estimate B i) ≤ δ

def Achievable (J : Source) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, ∃ B : Block J n, Good B R δ

def blockGap (i : Fin J.m) :=
  HC B.trial (estimate B J.ref) (eve B) -
    HC B.trial (estimate B J.ref) (estimate B i)

theorem good_gap {R δ : ℝ} (h : Good B R δ) (i : Fin J.m) (hi : i ∈ J.active) :
    (1 - 3 * δ) * log2 B.k - δ - 3 ≤ blockGap B i := by
  have : Nonempty (Fin B.k) := ⟨⟨0,B.hk⟩⟩
  have hs : log2 (Fintype.card (Fin B.k) : ℝ) -
      HC B.trial Prod.snd (eve B) ≤ δ := by simpa using h.2.1
  simpa only [Fintype.card_fin, blockGap] using
    advantage B.trial _ _ _ (eve B) (h.2.2 _ J.href) (h.2.2 i hi) hs

/-- Local memory and a single fresh letter. No protocol tree or block length
is an argument of the stationary optimization. -/
structure Scheme (J : Source) (T : Type) where
  s : ℕ
  e : ℕ
  r : ℕ
  f : ℕ
  init : ProbDist (Vec J s × Fin e)
  coins : Fin J.m → ProbDist (Fin r)
  send : Fin J.m → Fin s → Fin f
  readout : Fin s → T
  next : (i : Fin J.m) → Fin s → Fin (J.x i) → Fin r → Vec J f → Fin s
  retain : Fin e → Fin J.z → Vec J f → Fin e

variable {T : Type} [Fintype T] (D : Scheme J T)

def packet (s : Vec J D.s) : Vec J D.f := fun i => D.send i (s i)

def machine : Machine (Vec J D.s) (Fin D.e) (Letter J × Vec J D.r) T (Fin J.z × Vec J D.f) where
  init := D.init
  fresh := J.P.prod (piProdDist D.coins)
  update := fun w i => D.next i (w.1 i) (w.2.1.1 i) (w.2.2 i) (packet D w.1)
  obs := fun w => (w.2.1.2, packet D w.1)
  emit := fun s => D.readout (s J.ref)
  remember := fun w => D.retain w.1 w.2.1 w.2.2

def coord (i : Fin J.m) : Vec J D.s → Fin D.s := fun s => s i

def valueAt (i : Fin J.m) := gain (machine D) - price (machine D) (coord D i)

def strictStationary (J : Source) (R : ℝ) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (D : Scheme J T), Stationary (machine D) ∧
    ∀ i ∈ J.active, R < valueAt D i

/-- With nonnegative rates, this strict-cut formulation also covers capacity zero
without a hypothesis that an optimizer exists. -/
def CapacityFormula (J : Source) : Prop :=
  ∀ R : ℝ, 0 ≤ R → ((∃ R' > R, Achievable J R') ↔ strictStationary J R)

/-- Finite-run coding interface. A finite run need not be stationary.
The construction in Discussion repeats it with independent public initializations, uses
two random bins and then fixes the maps. -/
def FiniteRunCoding (J : Source) : Prop :=
  ∀ (T : Type) [Fintype T] (D : Scheme J T) (r : ℕ), 0 < r →
    ∀ R : ℝ, 0 < R →
    (∀ i ∈ J.active, (r : ℝ) * R <
      HC (pathLaw (machine D) r) (keys (machine D) r) (origin r ⊙ observations (machine D) r) -
      HC (pathLaw (machine D) r) (keys (machine D) r) (history (machine D) (coord D i) r)) →
    Achievable J R

/-- Batching interface, implemented in Batch. Only deterministic dependence, independent
sampling, transition and alphabet constraints occur here. In particular, there
is no rate, error or entropy inequality in this interface. The second factor
of the snapshot carries the ignored samples during the public rounds. Their
wiretap coordinates remain in the observer state up to the final reset. -/
def BatchImplementation (J : Source) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (B : Block J n) (b : ℕ), 0 < b →
    ∃ (D : Scheme J (Fin b → Fin B.k))
      (c : Cycle (machine D) (Fin (n*b + B.rounds + 1))
        ((Fin b → Sample B) × (Fin B.rounds → Letter J))),
      c.p = (iidDist B.trial b).prod (iidDist J.P B.rounds) ∧
      emitted c = liftPast (copies b (estimate B J.ref)) ∧
      Knows (liftPast (liftPast (copies b (eve B)) ⊙ Prod.snd) ⊙ Prod.snd) (oldView c) ∧
      ∀ i ∈ J.active, Knows ((coord D i ∘ Prod.fst) ∘ c.fill) Prod.fst ∧
        Knows (fun w => coord D i (c.fill (c.last,w)).1) (liftPast (copies b (estimate B i)))

run_cmd do
  for result in #[``good_gap] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.StationarySecretKey
