module
public import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.PrefixFibers
public import Mathlib.Order.PiLex
public import Mathlib.Order.Prod.Lex.Basic

/-! Exact deterministic SCL trace. At stage k, the active set stores all
full information assignments whose prefix has survived the first k bits.
Truncating and taking a finset image counts each candidate once. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.Prefix.Code
open MeasureTheory
open scoped Classical

variable {n : ℕ} {A : Set (Fin n)} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (d : Code A) (W : WordChannel μ (Fin n))

def truncInfo (i : Fin n) (c : Info A) : Info A := fun j => if j.val ≤ i then c j else 0

theorem trunc_same (i : Fin n) (b c : Info A) : truncInfo i b = truncInfo i c ↔ same i b c := by
  constructor
  · intro h j hj
    simpa [truncInfo, hj] using congrFun h j
  intro h
  funext j
  by_cases hj : j.val ≤ i <;> simp [truncInfo, hj]
  exact h j hj

def label (c : Info A) := toLex (fun j : Fin n => (d.fill c j).val)

theorem label_injective : Function.Injective d.label := by
  intro b c h
  apply d.fill_injective
  funext j
  exact ZMod.val_injective 2 (congrFun (toLex.injective h) j)

def key (i : Fin n) (y : Ω) (c : Info A) :=
  toLex (OrderDual.toDual (d.score W i y c), d.label c)

def finalKey (y : Ω) (c : Info A) :=
  toLex (OrderDual.toDual (W.density (d.fill c) y), d.label c)

def step (L : ℕ) (i : Fin n) (y : Ω) (s : Finset (Info A)) :=
  if i ∈ A then
    s.filter fun c =>
      ((s.image (truncInfo i)).filter (fun b => d.key W i y b < d.key W i y (truncInfo i c))).card < L
  else s

def active (L : ℕ) (y : Ω) : ℕ → Finset (Info A)
  | 0 => Finset.univ
  | k+1 => if h : k < n then d.step W L ⟨k,h⟩ y (active L y k) else active L y k

theorem antitone (L : ℕ) (y : Ω) : Antitone (d.active W L y) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [active]
  split
  · unfold step
    split
    · exact Finset.filter_subset _ _
    exact le_rfl
  exact le_rfl

theorem alive {L : ℕ} (hL : 0 < L) (y : Ω) (k : ℕ) : (d.active W L y k).Nonempty := by
  induction k with
  | zero => exact ⟨0, Finset.mem_univ _⟩
  | succ k ih =>
    rw [active]
    split
    · rename_i h
      let i : Fin n := ⟨k,h⟩
      unfold step
      split
      · obtain ⟨c,hc,hm⟩ := Finset.exists_min_image _ (fun c => d.key W i y (truncInfo i c)) ih
        refine ⟨c, Finset.mem_filter.mpr ⟨hc, ?_⟩⟩
        have he : ((d.active W L y k).image (truncInfo i)).filter
            (fun b => d.key W i y b < d.key W i y (truncInfo i c)) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro b hb
          obtain ⟨hb,hlt⟩ := Finset.mem_filter.mp hb
          obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
          exact (not_lt.mpr (hm v hv)) hlt
        dsimp only [i] at he
        simpa only [he, Finset.card_empty] using hL
      exact ih
    exact ih

def cutAt (L : ℕ) (i : Fin n) (c : Info A) : Set Ω :=
  {y | c ∈ d.active W L y i.val ∧ c ∉ d.active W L y (i.val+1)}

theorem cut_unique (L : ℕ) (i j : Fin n) (c : Info A) (y : Ω)
    (hi : y ∈ d.cutAt W L i c) (hj : y ∈ d.cutAt W L j c) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (hi.2 (d.antitone W L y (show i.val+1 ≤ j.val from h) hj.1))
  · exact h
  exact False.elim (hj.2 (d.antitone W L y (show j.val+1 ≤ i.val from h) hi.1))

theorem trace_same (L : ℕ) (i : Fin n) (b c : Info A) (h : same i b c)
    (y : Ω) (k : ℕ) (hk : k ≤ i.val + 1) :
    b ∈ d.active W L y k ↔ c ∈ d.active W L y k := by
  induction k with
  | zero => simp [active]
  | succ k ih =>
    have ht : k < n := by omega
    have he := (trunc_same (⟨k,ht⟩ : Fin n) b c).mpr (fun j hj =>
      h j (hj.trans (show (⟨k,ht⟩ : Fin n) ≤ i from Nat.le_of_succ_le_succ hk)))
    rw [active, dite_eq_left ht, step]
    split
    · rw [Finset.mem_filter, Finset.mem_filter, he, ih (by omega)]
    exact ih (by omega)

theorem trace_deterministic (L : ℕ) (i : Fin n) (y z : Ω)
    (h : ∀ j ≤ i, d.score W j y = d.score W j z)
    (k : ℕ) (hk : k ≤ i.val + 1) : d.active W L y k = d.active W L z k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ht : k < n := by omega
    rw [active, active, dite_eq_left ht, dite_eq_left ht, ih (by omega)]
    simp only [step, key, h ⟨k,ht⟩ (Nat.le_of_succ_le_succ hk)]
    congr!


/-- Every Boolean function of a finite set of measurable tests is measurable.
This also handles threshold equalities at positive-probability ties. -/
theorem finite_tests {α : Type*} [Fintype α] (test : α → Ω → Prop)
    (hm : ∀ a, MeasurableSet {y | test a y}) (S : Set Ω)
    (hS : ∀ y z, (∀ a, test a y ↔ test a z) → (y ∈ S ↔ z ∈ S)) :
    MeasurableSet S := by
  let fiber (p : α → Bool) := {y | ∀ a, test a y ↔ p a = true}
  have hf (p : α → Bool) : MeasurableSet (fiber p) := by
    unfold fiber
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro a
    cases hp : p a
    · simp only [Bool.false_eq_true, iff_false]; exact (hm a).compl
    simpa using hm a
  have he : S = ⋃ p : {p : α → Bool // (S ∩ fiber p).Nonempty}, fiber p.val := by
    ext y
    rw [Set.mem_iUnion]
    constructor
    · intro hy
      let p (a : α) := decide (test a y)
      have h : y ∈ fiber p := by intro a; simp [p]
      exact ⟨⟨p,y,hy,h⟩,h⟩
    rintro ⟨p,hp⟩
    obtain ⟨z,hz,hfz⟩ := p.property
    exact (hS z y (fun a => (hfz a).trans (hp a).symm)).mp hz
  rw [he]
  exact MeasurableSet.iUnion fun p => hf _

theorem key_test {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (a b : Lex (Fin n → ℕ)) :
    MeasurableSet {y | toLex (OrderDual.toDual (f y), a) < toLex (OrderDual.toDual (g y),b)} := by
  simp only [Prod.Lex.toLex_lt_toLex]
  change MeasurableSet {y | g y < f y ∨ f y = g y ∧ a < b}
  by_cases h : a < b
  · simp only [h, and_true, Set.ofPred_or]
    exact (measurableSet_lt hg hf).union (measurableSet_eq_fun hf hg)
  simp only [h, and_false, or_false]
  exact measurableSet_lt hg hf

theorem active_measurable (hm : ∀ u, Measurable (W.density u)) (L : ℕ) (k : ℕ) (c : Info A) :
    MeasurableSet {y | c ∈ d.active W L y k} := by
  let t (p : Fin n × Info A × Info A) (y : Ω) := d.key W p.1 y p.2.1 < d.key W p.1 y p.2.2
  have ms (i : Fin n) (a : Info A) : Measurable (fun y => d.score W i y a) :=
    Finset.measurable_fun_sum _ fun u _ => hm _
  apply finite_tests t (fun p => key_test (ms _ _) (ms _ _) _ _)
  intro y z h
  suffices d.active W L y k = d.active W L z k by simp [this]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [active, active, ih]
    split
    · rename_i hk
      rw [step,step]
      split
      · apply Finset.filter_congr
        intro b _
        have he := Finset.filter_congr (s := (d.active W L z k).image (truncInfo ⟨k,hk⟩))
          (fun a _ => h (⟨k,hk⟩,a,truncInfo ⟨k,hk⟩ b))
        exact iff_of_eq (congrArg (fun s => Finset.card s < L) he)
      rfl
    rfl


variable {L : ℕ} (hL : 0 < L)

def pick (hL : 0 < L) (y : Ω) :=
  (Finset.exists_min_image _ (d.finalKey W y) (d.alive W hL y n)).choose

theorem picked (hL : 0 < L) (y : Ω) :
    d.pick W hL y ∈ d.active W L y n ∧
    ∀ c ∈ d.active W L y n, d.finalKey W y (d.pick W hL y) ≤ d.finalKey W y c :=
  (Finset.exists_min_image _ (d.finalKey W y) (d.alive W hL y n)).choose_spec

theorem pick_measurable (hm : ∀ u, Measurable (W.density u)) (hL : 0 < L) (c : Info A) :
    MeasurableSet {y | d.pick W hL y = c} := by
  have he : {y | d.pick W hL y = c} =
      {y | c ∈ d.active W L y n} ∩
      ⋂ b, ({y | b ∈ d.active W L y n} ∩ {y | d.finalKey W y b < d.finalKey W y c})ᶜ := by
    ext y
    constructor
    · intro h
      change d.pick W hL y = c at h
      subst c
      exact ⟨(d.picked W hL y).1, Set.mem_iInter.mpr fun b hb =>
        (not_lt.mpr ((d.picked W hL y).2 b hb.1)) hb.2⟩
    rintro ⟨hc,hh⟩
    have hh' : d.finalKey W y c ≤ d.finalKey W y (d.pick W hL y) :=
      le_of_not_gt fun h => (Set.mem_iInter.mp hh _) ⟨(d.picked W hL y).1,h⟩
    have h := le_antisymm ((d.picked W hL y).2 c hc) hh'
    exact d.label_injective (congrArg Prod.snd (toLex.injective h))
  rw [he]
  exact (d.active_measurable W hm _ _ _).inter <| MeasurableSet.iInter fun b =>
    ((d.active_measurable W hm _ _ _).inter
      (key_test (hm (d.fill b)) (hm (d.fill c)) (d.label b) (d.label c))).compl

def scl (hm : ∀ u, Measurable (W.density u)) (hL : 0 < L) : Selection d W where
  cut := d.cutAt W L
  measurable i c := (d.active_measurable W hm L i.val c).inter
    (d.active_measurable W hm L (i.val+1) c).compl
  deterministic i c y z h := by
    simp only [cutAt, Set.mem_ofPred_eq, d.trace_deterministic W L i y z h i.val (by omega),
      d.trace_deterministic W L i y z h (i.val+1) le_rfl]
  disjoint := d.cut_unique W L
  winner := d.pick W hL
  selected := d.pick_measurable W hm hL
  kept y i hi := hi.2 (d.antitone W L y (show i.val+1 ≤ n from i.isLt) (d.picked W hL y).1)
  prefixCut i c b y h he := ⟨(d.trace_same W L i b c h y _ (by omega)).mpr he.1,
    fun hh => he.2 ((d.trace_same W L i b c h y _ le_rfl).mp hh)⟩

theorem survivor_iff (hm : ∀ u, Measurable (W.density u)) (hL : 0 < L)
    (c : Info A) (y : Ω) :
    y ∈ (d.decoder W (d.scl W hm hL)).survivor c ↔ c ∈ d.active W L y n := by
  constructor
  · intro h
    suffices ∀ k ≤ n, c ∈ d.active W L y k from this _ le_rfl
    intro k hk
    induction k with
    | zero => simp [active]
    | succ k ih =>
      by_contra he
      exact h (Set.mem_iUnion.mpr ⟨⟨k,hk⟩, ih (by omega), he⟩)
  intro hc h
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
  exact hi.2 (d.antitone W L y (show i.val+1 ≤ n from i.isLt) hc)

/-- The finite set in the estimator comprises discarded prefixes with all
unassigned information coordinates padded by zero. -/
def pruned (L : ℕ) (i : Fin n) (y : Ω) :=
  (d.active W L y i.val \ d.active W L y (i.val+1)).image (truncInfo i)

theorem pruned_mass (hm : ∀ u, Measurable (W.density u)) (hL : 0 < L)
    (i : Fin n) (y : Ω) :
    (∑ b ∈ d.pruned W L i y, d.score W i y b /
      2 ^ Fintype.card {j : Fin n // j ∉ A ∧ i < j}) =
      (d.decoder W (d.scl W hm hL)).released i y := by
  apply d.pruned_sum
  · intro c
    constructor
    · intro h
      refine ⟨truncInfo i c, Finset.mem_image.mpr ⟨c,Finset.mem_sdiff.mpr h,rfl⟩,?_⟩
      intro j hj
      simp [truncInfo,hj]
    rintro ⟨b,hb,hs⟩
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
    have he : same i c v := by
      intro j hj; simpa [truncInfo,hj] using hs j hj
    exact (d.scl W hm hL).prefixCut i v c y he (Finset.mem_sdiff.mp hv)
  intro c b hb t ht h1 h2
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp ht
  apply (trunc_same _ _ _).mpr
  intro j hj
  simpa [truncInfo,hj] using (h1 j hj).symm.trans (h2 j hj)

theorem winner_max (hL : 0 < L) (y : Ω) (c : Info A) (hc : c ∈ d.active W L y n) :
    W.density (d.fill c) y ≤ W.density (d.fill (d.pick W hL y)) y := by
  have h := (d.picked W hL y).2 c hc
  rw [finalKey, finalKey, Prod.Lex.toLex_le_toLex] at h
  rcases h with h|⟨h,_⟩
  · exact le_of_lt h
  exact le_of_eq (congrArg OrderDual.ofDual h.symm)

end InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.Prefix.Code
