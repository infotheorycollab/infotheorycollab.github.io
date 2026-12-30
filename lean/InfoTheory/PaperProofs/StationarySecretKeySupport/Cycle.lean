import InfoTheory.PaperProofs.StationarySecretKeySupport.Phase

/-!
# Entropy of a periodic implementation

The input certificate specifies one distributional transition per phase and
deterministic relations on states, never a hypothesis on the desired entropy.
The last phase can clear the honest memory. Eve still gets the full old view
when the emission is evaluated. There is no assumption that a block key is
uniform, secret or even correctly decoded.
-/

open InfoTheory InfoTheory.Bridge
noncomputable section
namespace InfoTheory.PaperProofs.StationarySecretKey

variable {S E U T Y I W L D : Type} [Fintype S] [Fintype E] [Fintype U]
  [Fintype T] [Fintype Y] [Fintype I] [Nonempty I] [Fintype W] [Fintype L] [Fintype D]
  {M : Machine S E U T Y}

def seedDraw (f : I × W → S × E) (r : I × W × U) : Draw S E U :=
  (f (r.1,r.2.1),r.2.2)

/-- The auxiliary draw in `W` fills one snapshot. The real tick uses a new
independent draw from `M.fresh`. -/
structure Cycle (M : Machine S E U T Y) (I W : Type) [Fintype I] [Nonempty I] [Fintype W] where
  p : ProbDist W
  fill : I × W → S × E
  shift : Equiv.Perm I
  last : I
  init : (ProbDist.uniform.prod p).map fill = M.init
  step : ∀ i, (p.prod M.fresh).map (slice (advance M ∘ seedDraw fill) i) =
    p.map (slice fill (shift i))
  before : Knows (Prod.snd ∘ fill) Prod.fst
  after : Knows (newE M ∘ seedDraw fill) Prod.fst
  recover : ∀ i, i ≠ last →
    Knows (slice (newE M ∘ seedDraw fill) i)
      (slice ((publicView M ⊙ startE) ∘ seedDraw fill) i)
  reset : ∀ u v, newS M (seedDraw fill (last,u)) = newS M (seedDraw fill (last,v))
  quiet : ∀ i, i ≠ last → ∀ w v, M.emit (fill (i,w)).1 = M.emit (fill (i,v)).1

variable (c : Cycle M I W)

def emitted (c : Cycle M I W) (w : W) : T := M.emit (c.fill (c.last,w)).1
def oldView (c : Cycle M I W) (w : W × U) : Y × E :=
  (publicView M ⊙ startE) (seedDraw c.fill (c.last,w))

omit [Fintype T] [Fintype Y] in
theorem cycle_law : (ProbDist.uniform.prod (c.p.prod M.fresh)).map (seedDraw c.fill) = law M := by
  unfold seedDraw law
  rw [push_phase, c.init]

omit [Fintype T] [Fintype Y] in
include c in
theorem cycle_stationary : Stationary M := by
  unfold Stationary
  rw [← cycle_law c, map_comp_eq]
  exact (shift_law _ _ (advance M ∘ seedDraw c.fill) c.fill c.shift c.step).trans c.init

omit [Fintype T] [Fintype Y] in
theorem cycle_cost :
    (Fintype.card I : ℝ) * initialCost M =
    ∑ i, HC (c.p.prod M.fresh) (slice (newS M ∘ seedDraw c.fill) i)
      (slice (newE M ∘ seedDraw c.fill) i) := by
  rw [← phase_sum _ _ c.after, HC_transport, cycle_law]
  unfold initialCost
  rw [← show (law M).map (newS M ⊙ newE M) = M.init from cycle_stationary c,
    ← HC_transport]
  rfl

omit [Fintype T] in
theorem cycle_memory (i : I) :
    HC (c.p.prod M.fresh) (slice (newS M ∘ seedDraw c.fill) i)
      (slice ((publicView M ⊙ startE) ∘ seedDraw c.fill) i) =
    HC (c.p.prod M.fresh) (slice (newS M ∘ seedDraw c.fill) i)
      (slice (newE M ∘ seedDraw c.fill) i) := by
  apply HC_two_ways
  · intro w v e
    exact congrArg M.remember (congrArg Prod.swap e)
  · by_cases h : i = c.last
    · subst i
      exact Or.inr fun w v _ => c.reset w v
    · exact Or.inl (c.recover i h)

/-- The old wiretap record has not been discarded from the conditioning. -/
theorem cycle_gain :
    (Fintype.card I : ℝ) * gain M = HC (c.p.prod M.fresh) (liftPast (emitted c)) (oldView c) := by
  let d := seedDraw (U := U) c.fill
  let y := (publicView M ⊙ startE) ∘ d
  let x := newS M ∘ d
  let t := symbol M ∘ d
  have ey : Knows y Prod.fst :=
    fun i j h => c.before (i.1,i.2.1) (j.1,j.2.1) (congrArg (@Prod.snd Y E) h)
  have eq : HC (law M) (newS M ⊙ symbol M) (publicView M ⊙ startE) =
      HC (ProbDist.uniform.prod (c.p.prod M.fresh)) (x ⊙ t) y := by
    rw [← cycle_law c, ← HC_transport]
    rfl
  rw [gain, mul_sub, eq, cycle_cost c, phase_sum _ _ ey, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single c.last]
  · rw [← cycle_memory c]
    change HC _ (slice x c.last ⊙ slice t c.last) (slice y c.last) - HC _ (slice x c.last)
      (slice y c.last) = _
    rw [HC_split]
    exact HC_two_ways _ _ (fun _ _ h => congrArg Prod.snd h)
      (Or.inl fun u v h => Prod.ext (c.reset u v) h)
  · intro i _ hi
    rw [← cycle_memory c]
    change HC _ (slice x i ⊙ slice t i) (slice y i) - HC _ (slice x i) (slice y i) = 0
    rw [HC_split]
    exact HC_zero _ (fun u v _ => c.quiet i hi u.1 v.1)
  · simp

omit [Fintype Y] in
theorem cycle_price (l : S → L) (clk : Knows ((l ∘ Prod.fst) ∘ c.fill) Prod.fst) :
    (Fintype.card I : ℝ) * price M l =
    HC c.p (emitted c) (fun w => l (c.fill (c.last,w)).1) := by
  unfold price
  rw [← c.init, ← HC_transport, phase_sum _ _ clk, Finset.sum_eq_single c.last]
  · rfl
  · intro i _ hi
    exact HC_zero _ fun w v _ => c.quiet i hi w v
  · simp

/-- A reset giving away at most the block view and an independent fresh
draw, and a decoder recoverable locally, suffice for the converse estimate. -/
theorem cycle_bound (l : S → L) (clk : Knows ((l ∘ Prod.fst) ∘ c.fill) Prod.fst)
    (view : W → D) (safe : Knows (liftPast view ⊙ Prod.snd) (oldView c))
    (decoder : W → T) (localDec : Knows (fun w => l (c.fill (c.last,w)).1) decoder) :
    HC c.p (emitted c) view - HC c.p (emitted c) decoder ≤
      (Fintype.card I : ℝ) * (gain M - price M l) := by
  rw [mul_sub, cycle_gain c, cycle_price c l clk]
  apply sub_le_sub _ (HC_mono _ _ localDec)
  rw [← HC_independent c.p M.fresh (emitted c) view]
  exact HC_mono _ _ safe

run_cmd do
  for result in #[``cycle_law,
      ``cycle_stationary,
      ``cycle_cost,
      ``cycle_memory,
      ``cycle_gain,
      ``cycle_price,
      ``cycle_bound] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.StationarySecretKey
