module
public import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Pointwise
public import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Trajectory
public import Mathlib.MeasureTheory.Function.Floor
public import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Direct
public import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Dictionary

@[expose] public section
noncomputable section

/-! ## Probe -/

/-! ## Probe -/

open MeasureTheory ProbabilityTheory Real Set Filter Matrix WithLp
open scoped RealInnerProductSpace
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Encode
open Stage.Pivot
variable {n B : ℕ} {U : Rotation n} {w r : Vec n} {e b : ℝ}

def direction (w r : Vec n) := fun i => w i*r i/Stage.norm w r
def backwards (U : Rotation n) (w r : Vec n) := Block.frame U.symm (direction w r)
def test (U : Rotation n) (w : Vec n) :=
  fun i j => Real.sqrt (w i/(n*Stage.avg w))*Block.axis U i j

theorem frame_inner (U : Rotation n) (x y : Vec n) :
    lin (Block.frame U.symm x) y = lin x (Block.frame U y) := by
  have hh := U.inner_map_map (U.symm (toLp 2 x)) (toLp 2 y)
  rw [U.apply_symm_apply] at hh
  simpa [lin,Block.frame,PiLp.inner_apply,mul_comm] using hh.symm

theorem frame_norm (U : Rotation n) (x : Vec n) : radiusSq (Block.frame U x) = radiusSq x := by
  change (∑ i, (U (toLp 2 x) i)^2) = ∑ i, (x i)^2
  rw [Finish.norm2,U.norm_map,←Finish.norm2]

theorem unit_direction (h : 0 < Stage.norm w r) : radiusSq (backwards U w r) = 1 := by
  rw [backwards,frame_norm]
  unfold direction radiusSq
  simp only [div_pow,←Finset.sum_div]
  rw [show (∑ i, (w i*r i)^2) = Stage.norm w r ^2 from
    (Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))).symm]
  exact div_self (by positivity)

theorem xi_eq (U : Rotation n) (w r z : Vec n) :
    lin (backwards U w r) z = Stage.xi w r (Block.frame U z) := by
  rw [backwards,frame_inner]
  simp [Stage.xi,lin,direction,Finset.sum_div,div_mul_eq_mul_div]

theorem score_eq (U : Rotation n) (hw : ∀ i, 0 ≤ w i) (hn : 0 < (n:ℝ))
    (hm : 0 < Stage.avg w) (z : Vec n) :
    score (test U w) z = Stage.energy w (Block.frame U z)/Stage.avg w := by
  have hh (i : Fin n) : lin (Block.axis U i) z = Block.frame U z i := by
    simpa [lin,col,Fintype.sum_prod_type] using
      Block.row_value U i (fun ij : Fin n × Fin 1 => z ij.1) 0
  have he (i : Fin n) : lin (test U w i) z =
      Real.sqrt (w i/(n*Stage.avg w))*Block.frame U z i := by
    rw [←hh,lin,lin,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by unfold test;ring
  rw [score,Stage.energy]
  change _ = ((∑ i, w i*(Block.frame U z i)^2)/n)/Stage.avg w
  rw [Finset.sum_div,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [he,mul_pow,Real.sq_sqrt (div_nonneg (hw i) (by positivity))];ring

theorem trace_test (U : Rotation n) (hw : ∀ i, 0 ≤ w i) (hn : 0 < (n:ℝ))
    (hm : 0 < Stage.avg w) : totalSq (test U w) = 1 := by
  have hh (i : Fin n) : radiusSq (test U w i) = w i/(n*Stage.avg w) := by
    simp only [radiusSq,test,mul_pow,←Finset.mul_sum,Block.unit_axis,mul_one]
    exact Real.sq_sqrt (div_nonneg (hw i) (by positivity))
  simp only [totalSq,hh,←Finset.sum_div]
  rw [show (∑ i, w i)=n*Stage.avg w by unfold Stage.avg;field_simp]
  exact div_self (by positivity)

theorem rank_test (U : Rotation n) (hw : ∀ i, 0 ≤ w i) (hn : 0 < (n:ℝ))
    (hm : 0 < Stage.avg w) (he : 0 < e) (hb : 0 < b)
    (hr : ∀ i, 4*b/e*w i ≤ ∑ j, w j) (v : Vec n) (hv : radiusSq v = 1) :
    score (test U w) v ≤ e/(4*b) := by
  rw [score_eq U hw hn hm,Stage.energy]
  have hh : radiusSq (Block.frame U v) = 1 := (frame_norm _ _).trans hv
  have h₁ (i : Fin n) : w i ≤ e/(4*b)*n*Stage.avg w := by
    have hi := hr i
    unfold Stage.avg
    field_simp at hi ⊢
    nlinarith
  change ((∑ i, w i*(Block.frame U v i)^2)/n)/Stage.avg w ≤ _
  rw [div_le_iff₀ hm,div_le_iff₀ hn,mul_right_comm _ (Stage.avg w)]
  refine le_trans (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (h₁ i) (sq_nonneg _)) ?_
  rw [←Finset.mul_sum,show (∑ i, Block.frame U v i^2)=1 from hh,mul_one]

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Encode

/-! ## Scan -/

open MeasureTheory ProbabilityTheory Real Set Filter Matrix WithLp
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Encode
open Stage.Pivot
variable {n B : ℕ} {U : Rotation n} {w r : Vec n} {e b : ℝ}

scoped instance {α : Type} : MeasurableSpace (Option α) := ⊤
scoped instance {α : Type} : MeasurableSingletonClass (Option α) := ⟨fun _ => trivial⟩

abbrev Row (n B : ℕ) := Fin B → Vec n

def data (mesh : Bool) (Z : Row n B) := if mesh then Test.rounded Z else Z

theorem data_measurable (mesh : Bool) : Measurable (data (n:=n) (B:=B) mesh) := by
  cases mesh with
  | false => exact measurable_id
  | true =>
    have hh : Measurable (quantize (n:=n) (B:=B)) := by
      apply Measurable.of_eval
      intro ij
      simp only [quantize,Stage.roundTo,round_eq]
      fun_prop
    exact (Test.flatten n B).symm.measurable.comp (hh.comp (Test.flatten n B).measurable)

def decideAt {X : Type} (E : Set X) (x : X) : Bool := by
  classical
  exact decide (x ∈ E)
@[simp] theorem at_true {X : Type} (E : Set X) (x : X) : decideAt E x = true ↔ x ∈ E := by
  simp [decideAt]

theorem decide_measurable {X : Type} [MeasurableSpace X] {E : Set X} (h : MeasurableSet E) :
    Measurable (decideAt E) := by
  classical
  have he : decideAt E = E.piecewise (fun _ => true) (fun _ => false) := by
    ext x
    by_cases hx : x ∈ E <;> simp [decideAt,hx]
  rw [he]
  exact Measurable.piecewise h measurable_const measurable_const

def windowTest (U : Rotation n) (w : Vec n) (e b : ℝ) (r z : Vec n) :=
  z ∈ Test.band e b (backwards U w r)
def quality (U : Rotation n) (w : Vec n) (e : ℝ) (z : Vec n) :=
  score (test U w) z ≤ 1+2*e

def earlier (j : Fin B) (v : Fin B → Bool) :=
  ((Finset.Iio j).filter (fun i => v i)).card

def eligible (v t : Fin B → Bool) (N : ℕ) :=
  Finset.univ.filter fun i => v i ∧ t i ∧ earlier i v < N

def first (v t : Fin B → Bool) (N : ℕ) : Option (Fin B) :=
  if h : (eligible v t N).Nonempty then some ((eligible v t N).min' h) else none

def candidate (U : Rotation n) (w : Vec n) (e b : ℝ) (N : ℕ)
    (r : Vec n) (Z : Row n B) :=
  first (fun i => decideAt {x | windowTest U w e b r x} (Z i))
    (fun i => decideAt {x | quality U w e x} (Z i)) N

theorem candidate_measurable (U : Rotation n) (w : Vec n) (e b : ℝ) (N : ℕ) :
    Measurable (fun p : Vec n × Row n B => candidate U w e b N p.1 p.2) := by
  let A := fun i : Fin B => {p : Vec n × Row n B | windowTest U w e b p.1 (p.2 i)}
  let C := fun i : Fin B => {p : Vec n × Row n B | quality U w e (p.2 i)}
  have ha (i) : MeasurableSet (A i) := by
    have hv : Measurable (fun p : Vec n × Row n B => lin (backwards U w p.1) (p.2 i)) := by
      unfold lin backwards Block.frame direction Stage.norm
      fun_prop
    exact hv measurableSet_Icc
  have hc (i) : MeasurableSet (C i) :=
    measurableSet_le (by unfold score lin;fun_prop) measurable_const
  have h : Measurable (fun p => ((fun i => decideAt (A i) p),fun i => decideAt (C i) p)) :=
    (Measurable.of_eval (fun i => decide_measurable (ha i))).prodMk
      (Measurable.of_eval fun i => decide_measurable (hc i))
  let F := fun p : (Fin B → Bool) × (Fin B → Bool) => first p.1 p.2 N
  have ht : Measurable F := measurable_of_countable F
  convert ht.comp h using 1
  funext p
  unfold candidate F
  simp only [Function.comp_apply]
  congr 1

theorem candidate_none (U : Rotation n) (w : Vec n) (e b : ℝ) (N : ℕ)
    (r : Vec n) (Z : Row n B) :
    candidate U w e b N r Z = none ↔
      ¬Test.scan N e b (backwards U w r) (test U w) Z := by
  classical
  have ht (j : Fin B) : earlier j (fun i => decideAt (Test.band e b (backwards U w r)) (Z i)) =
      Test.tally (Test.band e b (backwards U w r)) Z j := by
    unfold earlier Test.tally
    simp
  simp [candidate,first,Finset.Nonempty,eligible,ht,Test.scan,quality,windowTest]

theorem candidate_pass {N : ℕ} {Z : Row n B} {j : Fin B}
    (h : candidate U w e b N r Z = some j) :
    Real.sqrt (2*(1-e)*b) ≤ lin (backwards U w r) (Z j) ∧
      score (test U w) (Z j) ≤ 1+2*e := by
  unfold candidate first at h
  split at h
  next hh =>
    have ht := Finset.mem_filter.mp (Finset.min'_mem _ hh)
    rw [← Option.some.inj h]
    exact ⟨(show windowTest _ _ _ _ _ _ from (at_true _ _).mp ht.2.1).1,
      (at_true _ _).mp ht.2.2.1⟩
  contradiction

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Encode

/-! ## Action -/

open MeasureTheory ProbabilityTheory Real Set Filter Matrix WithLp
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Encode
open Stage.Pivot
variable {n B : ℕ}

structure Plan (n : ℕ) where
  U : Rotation n
  x : Vec n
  s : ℕ → ℝ
  e : ℝ
  b : ℝ
  L : ℝ
  length : ℕ
  N : ℕ
  mesh : Bool
  Lpos : 0 < L
  Dpos : 0 < Stage.avg (Stage.weight x (s 0))
  step : ∀ i, i < length → Stage.Step x (s i) (s (i+1)) e b
  rank : ∀ i, i < length → ∀ j, 4*b/e * Stage.weight x (s (i+1)) j ≤
    ∑ t, Stage.weight x (s (i+1)) t

namespace Plan
variable (P : Plan n)

def weights (i : ℕ) := Stage.weight P.x (P.s i)
def target := Stage.avg (P.weights 0)
def stride := Stage.stride P.e P.b n
def ref (i : ℕ) := Stage.reference P.target (Stage.avg (P.weights (i+1))) P.e n P.L P.stride
def ideal (i : ℕ) (r : Vec n) := Stage.beta (P.weights (i+1)) r P.stride

/-- The outer option indicates a skip. The inner option indicates a zero step. -/
abbrev Token (B : ℕ) := Option (Option (Fin B × ℕ))

def emit (i : ℕ) (r : Vec n) (Z : Row n B) : Token B :=
  if i < P.length then
    if P.ideal i r < P.ref i then some none else
      (candidate P.U (P.weights (i+1)) P.e P.b P.N r (data P.mesh Z)).map fun j =>
        some (j,Stage.symbol P.e (P.ref i) (P.ideal i r))
  else some none

def offset (i : ℕ) (Z : Row n B) : Token B → Vec n
  | some (some (j,q)) => fun t =>
      Stage.decode P.e (P.ref i) q*(Block.frame P.U (data P.mesh Z j) t / Real.sqrt n)
  | _ => 0

abbrev State (n : ℕ) := ℕ × Vec n

def evolve (i : ℕ) (r : Vec n) (Z : Row n B) (v : Token B) : State n :=
  (if i < P.length ∧ v ≠ none then i+1 else i,r-P.offset i Z v)

theorem send_measurable {X : Type} [MeasurableSpace X] {u : X → Option (Fin B)}
    {s : X → ℕ} {a : X → ℝ} (hu : Measurable u) (hs : Measurable s) (ha : Measurable a)
    (R : ℝ) (A : Prop) [Decidable A] :
    Measurable (fun x => if A then
      if a x < R then some none else (u x).map (fun j => some (j,s x)) else some none) := by
  let G := fun w : Option (Fin B) × ℕ => w.1.map (fun j => some (j,w.2))
  have hg : Measurable G := measurable_of_countable G
  by_cases h : A
  · simp only [ite_eq_left h]
    exact Measurable.ite (measurableSet_lt ha measurable_const)
      (measurable_const (a:=(some none : Token B))) (hg.comp (hu.prodMk hs))
  simp only [ite_eq_right h];exact measurable_const

theorem ideal_measurable (i : ℕ) : Measurable (P.ideal i) := by
  unfold ideal Stage.beta Stage.rho Stage.norm
  fun_prop

theorem second_input {A X Y : Type} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
    {g : A → X → Y} {f : X → X}
    (hg : Measurable (fun p : A × X => g p.1 p.2)) (hf : Measurable f) :
    Measurable (fun p : A × X => g p.1 (f p.2)) :=
  hg.comp (measurable_fst.prodMk (hf.comp measurable_snd))

theorem trial_measurable (i : ℕ) : Measurable (fun p : Vec n × Row n B =>
      candidate P.U (P.weights (i+1)) P.e P.b P.N p.1 (data P.mesh p.2)) :=
  second_input (g:=candidate P.U (P.weights (i+1)) P.e P.b P.N)
    (candidate_measurable (B:=B) P.U (P.weights (i+1)) P.e P.b P.N) (data_measurable P.mesh)

theorem code_measurable (i : ℕ) :
    Measurable (fun r => Stage.symbol P.e (P.ref i) (P.ideal i r)) := by
  unfold Stage.symbol
  exact Measurable.nat_floor (((P.ideal_measurable i).div_const (P.ref i)).log.div_const
    (Real.log (1+P.e/10)))

theorem emit_measurable (i : ℕ) :
    Measurable (fun p : Vec n × Row n B => P.emit i p.1 p.2) := by
  exact send_measurable (P.trial_measurable (B:=B) i) ((P.code_measurable i).comp measurable_fst)
    ((P.ideal_measurable i).comp measurable_fst) (P.ref i) (i < P.length)

theorem offset_measurable (i : ℕ) (v : Token B) : Measurable (fun Z => P.offset i Z v) := by
  rcases v with _|(_|⟨j,q⟩)
  · exact measurable_const
  · exact measurable_const
  have h : Measurable (fun z : Vec n => fun t =>
      Stage.decode P.e (P.ref i) q*(Block.frame P.U z t / Real.sqrt n)) := by
    unfold Block.frame
    fun_prop
  exact h.comp ((measurable_pi_apply _).comp (data_measurable _))

theorem joint {V : Type} [MeasurableSpace V] {g : ℕ → Vec n → Row n B → V}
    (hg : ∀ i, Measurable (fun p : Vec n × Row n B => g i p.1 p.2)) :
    Measurable (fun p : State n × Row n B => g p.1.1 p.1.2 p.2) := by
  have h : Measurable (fun p : ℕ × Vec n × Row n B => g p.1 p.2.1 p.2.2) :=
    measurable_from_prod_countable_right hg
  exact h.comp (show Measurable (fun p : State n × Row n B => (p.1.1,p.1.2,p.2)) by fun_prop)

def machine (B : ℕ) : Pool.Machine (State n) (Row n B) where
  step := fun p => P.evolve p.1.1 p.1.2 p.2 (P.emit p.1.1 p.1.2 p.2)
  skip := {p | P.emit p.1.1 p.1.2 p.2 = none}
  test := (joint (g:=P.emit) P.emit_measurable) (measurableSet_singleton none)
  update := by
    refine joint (g:=fun i r Z => P.evolve i r Z (P.emit i r Z)) (fun i => ?_)
    have h : Measurable (fun p : Token B × Vec n × Row n B =>
        P.evolve i p.2.1 p.2.2 p.1) := by
      apply measurable_from_prod_countable_right
      intro v
      exact (measurable_const (a:=if i < P.length ∧ v ≠ none then i+1 else i)).prodMk (measurable_fst.sub ((P.offset_measurable i v).comp measurable_snd))
    exact h.comp ((P.emit_measurable i).prodMk measurable_id)

end Plan
end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Encode

/-! ## Use -/

open MeasureTheory ProbabilityTheory Real Set Filter Matrix WithLp
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Encode
open Stage.Pivot
variable {n B : ℕ} {e b p : ℝ}

def reliability (n B N : ℕ) (e b p : ℝ) (mesh : Bool) :=
  ∀ (u : Vec n) (A : Fin n → Vec n), radiusSq u = 1 → totalSq A = 1 →
    score A u ≤ e/(4*b) →
    (columns n B).real {Z | ¬Test.scan N e b u A (data mesh Z)} ≤ p

theorem reliable (he : 0 < e) (hu : e ≤ 1/20) :
    ∀ᶠ n : ℕ in atTop,
      (∀ mesh, reliability n (Sections.first n) (Test.capped e n) e (Real.log (Sections.first n))
        (Real.exp (-(9*Real.log n))) mesh) ∧
      reliability n (Sections.first n) (Test.exactCap e n) e (Real.log (Sections.first n))
        (Real.exp (-(e/4*(Sections.first n:ℝ)^(e/2)))) false := by
  filter_upwards [Test.stage_one he hu] with n h
  constructor
  · intro mesh u A h₁ h₂ h₃
    cases mesh
    · exact (h u A h₁ h₂ h₃).2.1
    exact (h u A h₁ h₂ h₃).1
  exact fun u A h₁ h₂ h₃ => (h u A h₁ h₂ h₃).2.2

namespace Plan
variable (P : Plan n) {i : ℕ}

theorem valid (hi : i < P.length) :
    (∀ j, 0 ≤ P.weights (i+1) j) ∧ 0 < Stage.avg (P.weights (i+1)) := by
  have h := P.step i hi
  exact ⟨fun j => (h.basic j).1.trans (h.basic j).2.1, h.pos.trans_le h.mean_bounds.1⟩

theorem reliable_step (h : reliability n B P.N P.e P.b p P.mesh) (hp : 0 ≤ p) (s : State n) :
    (columns n B).real {Z | (s,Z) ∈ (P.machine B).skip} ≤ p := by
  obtain ⟨i,r⟩ := s
  change (columns n B).real {Z | P.emit i r Z = none} ≤ p
  by_cases hi : i < P.length
  · obtain ⟨hw,hm⟩ := P.valid hi
    have ht := P.step i hi
    by_cases hr : P.ideal i r < P.ref i
    · simpa [emit,hi,hr] using hp
    have hy : 0 < P.ref i := Stage.reference_pos ht.err ht.dim P.Lpos ht.stride_pos
    have hv : 0 < Stage.norm (P.weights (i+1)) r := by
      apply lt_of_le_of_ne (Real.sqrt_nonneg _)
      intro hh
      change 0 = Stage.norm (P.weights (i+1)) r at hh
      have hn := hy.trans_le (le_of_not_gt hr)
      rw [ideal,Stage.beta,Stage.rho,←hh] at hn
      simp at hn
    have hu := unit_direction (U:=P.U) hv
    have hx := h _ _ hu (trace_test P.U hw ht.dim hm)
      (rank_test P.U hw ht.dim hm ht.err ht.size (P.rank i hi) _ hu)
    simpa only [emit,ite_eq_left hi,ite_eq_right hr,Option.map_eq_none_iff,candidate_none] using hx
  simpa [emit,hi] using hp

def potential (s : State n) := Stage.energy (P.weights s.1) s.2
def allowance (i : ℕ) := P.e/(4*(n:ℝ)^2*P.L)*Stage.gap P.x (P.s i) (P.s (i+1))*P.target
def bounded (i : ℕ) (r : Vec n) (C : ℝ) :=
  Stage.rho (P.weights (i+1)) r ≤ C*(P.e*P.target/(20*(n:ℝ)^2*P.L))

def fits (C e : ℝ) : Token B → Prop
  | some (some (_,q)) => q ≤ ⌊Real.log C/(2*Real.log (1+e/10))⌋₊
  | _ => True

theorem can_use (hi : i < P.length) {r : Vec n} {C : ℝ} (hh : P.bounded i r C)
    (Z : Row n B) (hs : P.emit i r Z ≠ none) :
    fits C P.e (P.emit i r Z) ∧
    Stage.energy (P.weights (i+1)) (r - P.offset i Z (P.emit i r Z)) -
      Stage.energy (P.weights i) r ≤ P.allowance i := by
  have ht := P.step i hi
  have hr : 0 ≤ P.allowance i := by
    have hg : 0 ≤ Stage.gap P.x (P.s i) (P.s (i+1)) :=
      (mul_nonneg (sub_nonneg.mpr ht.dec.le) ht.pos.le).trans ht.lower
    have := ht.err
    have := P.Lpos
    have hn := ht.dim
    have hd : 0 < P.target := P.Dpos
    unfold allowance;positivity
  rw [emit,ite_eq_left hi] at hs ⊢
  split_ifs with h
  · exact ⟨trivial,by simp only [offset,sub_zero];exact ht.shortcut r P.Lpos P.Dpos h⟩
  obtain ⟨hw,hm⟩ := P.valid hi
  obtain ⟨hq,hv⟩ := ht.encoded r P.Lpos P.Dpos (le_of_not_gt h) hh
  cases he : candidate P.U (P.weights (i+1)) P.e P.b P.N r (data P.mesh Z) with
  | none => simp [h,he] at hs
  | some j =>
    obtain ⟨h₁,h₂⟩ := candidate_pass he
    rw [xi_eq] at h₁
    rw [score_eq P.U hw ht.dim hm] at h₂
    exact ⟨hq,(sub_nonpos.mpr (hv _ h₁ h₂).le).trans hr⟩

end Plan
end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Encode

/-! ## RangeStep -/

open MeasureTheory ProbabilityTheory Real Set Filter Matrix WithLp
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Encode.Plan
open Stage.Pivot
variable {n B : ℕ} (P : Plan n) {i : ℕ} {C F : ℝ}

theorem next_energy (hi : i < P.length) (r : Vec n) :
    Stage.energy (P.weights (i+1)) r ≤ 2*Stage.energy (P.weights i) r := by
  have h := P.step i hi
  rw [Stage.energy,Stage.energy,Stage.avg,Stage.avg,←mul_div_assoc,Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ h.dim.le
  apply Finset.sum_le_sum
  intro j _
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  obtain ⟨ha,hm,hh,_⟩ := h.basic j
  unfold weights
  linarith [mul_le_mul_of_nonneg_right ((h.delta j).trans (by linarith [h.small] : P.e/2 ≤ 1/2))
    (ha.trans hm)]

def spent (i : ℕ) := ∑ j ∈ Finset.range i, P.allowance j
def total := ∑ j ∈ Finset.range P.length, Stage.gap P.x (P.s j) (P.s (j+1))

theorem expense (h : P.total ≤ 2*P.L) (i : ℕ) (hi : i ≤ P.length) :
    P.spent i ≤ P.e/(2*(n:ℝ)^2)*P.target ∨ P.length = 0 := by
  by_cases hh : P.length = 0
  · exact Or.inr hh
  left
  have ht := P.step 0 (by omega)
  have hn := ht.dim
  have he := ht.err
  have hl := P.Lpos
  have hd : 0 < P.target := P.Dpos
  have hs : (∑ j ∈ Finset.range i, Stage.gap P.x (P.s j) (P.s (j+1))) ≤ P.total := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi)
    intro j hj _
    have hw := P.step j (Finset.mem_range.mp hj)
    exact (mul_nonneg (sub_nonneg.mpr hw.dec.le) hw.pos.le).trans hw.lower
  unfold spent allowance
  rw [← Finset.sum_mul,←Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hs.trans h)
    (by positivity)) hd.le).trans_eq ?_
  field_simp; ring

/-- A single inequality controls the dynamic range in both cutoff regimes. -/
structure Limit (P : Plan n) (C F : ℝ) : Prop where
  cost : P.total ≤ 2*P.L
  bound : P.e/(4*P.b)*n*(2*(F+P.e/(2*(n:ℝ)^2)*P.target)) ≤
    C*(P.e*P.target/(20*(n:ℝ)^2*P.L))

theorem bounded_at (h : P.Limit C F) (hi : i < P.length) (r : Vec n)
    (hf : Stage.energy (P.weights i) r ≤ F+P.spent i) : P.bounded i r C := by
  have ht := P.step i hi
  have hb := ht.size
  have he := ht.err
  have hs := (P.expense h.cost i hi.le).resolve_right (by omega)
  refine (ht.rho_bound r (P.rank i hi)).trans (le_trans ?_ h.bound)
  exact mul_le_mul_of_nonneg_left ((P.next_energy hi r).trans
    (mul_le_mul_of_nonneg_left (hf.trans (add_le_add_right hs _)) (by norm_num))) (by positivity)

theorem additive_limit (h : P.total ≤ 2*P.L) (hn : 1 ≤ (n:ℝ)) (hb : 1 ≤ P.b)
    (he : 0 < P.e) (hu : P.e ≤ 1/20) {d : ℝ} (hd : 0 < d) (ht : d ≤ P.target)
    (ht' : P.target ≤ 2) : P.Limit (80*(n:ℝ)^4*P.L/(P.e*d)) n := by
  have hp := P.Lpos
  have hn' : 0 < (n:ℝ) := by linarith
  have hb' : 0 < P.b := by linarith
  refine ⟨h,?_⟩
  have hi : P.e/(2*(n:ℝ)^2)*P.target ≤ n := by
    field_simp
    nlinarith [le_self_pow₀ hn (by decide : 3 ≠ 0)]
  calc
    _ ≤ 1*n*(2*((n:ℝ)+n)) := by
      have hx : P.e/(4*P.b) ≤ 1 := by field_simp;linarith
      have ht'' : 0 < P.target := P.Dpos
      gcongr
    _ ≤ _ := by field_simp;linarith

theorem zero_limit (h : P.total ≤ 2*P.L) (hn : 1 ≤ (n:ℝ)) (hb : 1 ≤ P.b)
    (he : 0 < P.e) (hu : P.e ≤ 1/20) (hl : 1 ≤ (n:ℝ)*P.L) :
    P.Limit (1000*(n:ℝ)^4*P.L^2) (40*n*P.L*P.target) := by
  have hp := P.Lpos
  have hn' : 0 < (n:ℝ) := by linarith
  have hb' : 0 < P.b := by linarith
  have hd : 0 < P.target := P.Dpos
  refine ⟨h,?_⟩
  have hi : P.e/(2*(n:ℝ)^2) ≤ n*P.L := le_trans
    (show P.e/(2*(n:ℝ)^2) ≤ 1 by field_simp;nlinarith) hl
  calc
    _ ≤ P.e/4*n*(2*(40*n*P.L*P.target+n*P.L*P.target)) := by
      have hx : P.e/(4*P.b) ≤ P.e/4 := by field_simp;linarith
      gcongr
    _ ≤ _ := by field_simp;norm_num

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Encode.Plan

/-! ## Run -/

open MeasureTheory ProbabilityTheory Real Set Filter Matrix WithLp
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Encode.Plan
open Stage.Pivot
variable {n B : ℕ} (P : Plan n) {C F : ℝ}

def run : (t : ℕ) → State n → (Fin t → Row n B) → State n × (Fin t → Token B)
  | 0, s, _ => (s,Fin.elim0)
  | t+1, s, Z =>
    let v := P.emit s.1 s.2 (Z 0)
    let y := run t ((P.machine B).step (s,Z 0)) (fun j => Z j.succ)
    (y.1,Fin.cons v y.2)

def inv (F : ℝ) (s : State n) := s.1 ≤ P.length ∧ P.potential s ≤ F+P.spent s.1

theorem evolve_inv (h : P.Limit C F) (s : State n) (hs : P.inv F s) (Z : Row n B) :
    P.inv F ((P.machine B).step (s,Z)) ∧ fits C P.e (P.emit s.1 s.2 Z) := by
  obtain ⟨i,r⟩ := s
  obtain ⟨hi,hr⟩ := hs
  change i ≤ P.length at hi
  change Stage.energy (P.weights i) r ≤ F+P.spent i at hr
  change P.inv F (P.evolve i r Z (P.emit i r Z)) ∧ fits C P.e (P.emit i r Z)
  by_cases hx : i < P.length
  · by_cases hy : P.emit i r Z = none
    · simpa [hy,evolve,offset,fits,inv,potential] using And.intro hi hr
    obtain ⟨hq,hh⟩ := P.can_use hx (P.bounded_at h hx r hr) Z hy
    refine ⟨?_,hq⟩
    simp only [evolve,ite_eq_left (And.intro hx hy),inv,potential]
    refine ⟨hx,?_⟩
    rw [show P.spent (i+1) = P.spent i + P.allowance i by rw [spent,spent,Finset.sum_range_succ]]
    linarith
  simpa [emit,hx,evolve,offset,fits,inv,potential] using And.intro hi hr

theorem run_inv (h : P.Limit C F) (t : ℕ) (s : State n) (hs : P.inv F s)
    (Z : Fin t → Row n B) :
    P.inv F (P.run t s Z).1 ∧ (∀ i, fits C P.e ((P.run t s Z).2 i)) ∧
    ((P.run t s Z).1.1=P.length ∨
      (s.1:ℝ)+t ≤ (P.run t s Z).1.1 + Pool.count (P.machine B) t s Z) := by
  induction t generalizing s with
  | zero => simp [run,Pool.count,hs]
  | succ t ih =>
    obtain ⟨hs',hv⟩ := P.evolve_inv h s hs (Z 0)
    obtain ⟨hi,hj,hk⟩ := ih _ hs' (fun j => Z j.succ)
    rw [run]
    refine ⟨hi,?_,?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => simpa using hv
      | succ j => simpa using hj j
    rcases hk with hk|hk
    · exact Or.inl hk
    let t' := (P.machine B).step (s,Z 0)
    have hx : s.1 < P.length ∨ t'.1 = P.length := by
      have hh := hs.1
      by_cases h₀ : s.1 < P.length
      · exact Or.inl h₀
      right
      change (if s.1 < P.length ∧ P.emit s.1 s.2 (Z 0) ≠ none then s.1+1 else s.1) = _
      rw [ite_eq_right (fun h => h₀ h.1)]
      omega
    have ho : ∀ (t : ℕ) (s : State n) (Z : Fin t → Row n B), s.1 = P.length →
        (P.run t s Z).1.1 = P.length := by
      intro u
      induction u with
      | zero => exact fun _ _ h => h
      | succ u hh =>
        intro v z hv
        rw [run]
        apply hh
        change (if v.1 < P.length ∧ P.emit v.1 v.2 (z 0) ≠ none then v.1+1 else v.1) = _
        simp [hv]
    rcases hx with hx|hx
    · right
      have hy : (s.1:ℝ)+1 = (t'.1:ℝ) + (P.machine B).skip.indicator
          (fun _ => (1:ℝ)) (s,Z 0) := by
        change _ = (↑((if s.1 < P.length ∧ P.emit s.1 s.2 (Z 0) ≠ none then s.1+1 else s.1):ℕ):ℝ) + _
        by_cases h₀ : P.emit s.1 s.2 (Z 0) = none
        · rw [Set.indicator_of_mem (show (s,Z 0) ∈ (P.machine B).skip from h₀)]
          simp [h₀]
        rw [Set.indicator_of_notMem (show (s,Z 0) ∉ (P.machine B).skip from h₀)]
        simp [hx,h₀]
      rw [Pool.count,Nat.cast_succ]
      dsimp only
      unfold t' at hy
      linarith
    exact Or.inl (ho t t' (fun j => Z j.succ) hx)

theorem completed (h : P.Limit C F) (t : ℕ) (r : Vec n)
    (hr : Stage.energy (P.weights 0) r ≤ F) (Z : Fin t → Row n B)
    (hs : Pool.count (P.machine B) t (0,r) Z < t-(P.length:ℝ)) :
    let y := P.run t (0,r) Z
    y.1.1 = P.length ∧ (∀ i, fits C P.e (y.2 i)) ∧
      Stage.energy (P.weights P.length) y.1.2 ≤ F+P.spent P.length := by
  have hh : P.inv F (0,r) := by simpa [inv,potential,spent] using hr
  obtain ⟨hi,hj,hk⟩ := P.run_inv h t _ hh Z
  have ht := hi.1
  have hu := hi.2
  have hx := hk.resolve_right (by
    push_cast
    have hh' : ((P.run t (0,r) Z).1.1:ℝ) ≤ P.length := by exact_mod_cast ht
    linarith)
  unfold potential at hu
  rw [hx] at hu
  exact ⟨hx,hj,hu⟩

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Encode.Plan

/-! ## Replay -/

open MeasureTheory ProbabilityTheory Real Set Filter Matrix WithLp
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Encode.Plan
open Stage.Pivot
variable {n B : ℕ}

/-- The decoder needs just one change bit per used step. The initial exponent
cancels from the ratio in the reference amplitude. -/
def changes (P : Plan n) (i : ℕ) : Bool :=
  decide (Stage.level (Stage.avg (P.weights (i+1))) ≠ Stage.level (Stage.avg (P.weights i)))

def shift (v : ℕ → Bool) (i : ℕ) : ℤ := ∑ j ∈ Finset.range i, if v j then 1 else 0

def amplitude (v : ℕ → Bool) (e b L : ℝ) (n i : ℕ) :=
  Real.sqrt (e/(10*(n:ℝ)^2*L)*(2:ℝ)^(-shift v (i+1))*n*Stage.stride e b n)

theorem read_changes (P : Plan n) (i : ℕ) (hi : i ≤ P.length) :
    shift P.changes i = Stage.level (Stage.avg (P.weights i)) - Stage.level P.target := by
  induction i with
  | zero => simp [target,shift]
  | succ i ih =>
    have hh := (P.step i hi).tracking
    have hw : Stage.level (Stage.avg (P.weights (i+1))) - Stage.level (Stage.avg (P.weights i)) = 0 ∨
        Stage.level (Stage.avg (P.weights (i+1))) - Stage.level (Stage.avg (P.weights i)) = 1 := hh
    rw [shift,Finset.sum_range_succ,← shift,ih (by omega),changes]
    split <;> simp_all only [decide_eq_true_eq,ne_eq,not_not] <;> omega

theorem amplitude_eq (P : Plan n) (i : ℕ) (hi : i < P.length) :
    amplitude P.changes P.e P.b P.L n i = P.ref i := by
  rw [amplitude,P.read_changes _ hi,neg_sub,zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0)]
  rfl

def term (mesh : Bool) (e b L : ℝ) (v : ℕ → Bool) (i : ℕ) (Z : Row n B) :
    Token B → Vec n
  | some (some (j,q)) => fun r =>
      Stage.decode e (amplitude v e b L n i) q*(data mesh Z j r / Real.sqrt n)
  | _ => 0

def next (i length : ℕ) (v : Token B) := if i < length ∧ v ≠ none then i+1 else i

def reproduce (mesh : Bool) (e b L : ℝ) (v : ℕ → Bool) (length : ℕ) :
    (t : ℕ) → ℕ → (Fin t → Row n B) → (Fin t → Token B) → Vec n
  | 0, _, _, _ => 0
  | t+1, i, Z, q => term mesh e b L v i (Z 0) (q 0) +
    reproduce mesh e b L v length t (next i length (q 0)) (fun j => Z j.succ) (fun j => q j.succ)

theorem frame_zero (U : Rotation n) : Block.frame U 0 = 0 := by
  ext i; simp [Block.frame]

theorem rotate_term (P : Plan n) (i : ℕ) (r : Vec n) (Z : Row n B) :
    Block.frame P.U (term P.mesh P.e P.b P.L P.changes i Z (P.emit i r Z)) =
      P.offset i Z (P.emit i r Z) := by
  by_cases hi : i < P.length
  · cases P.emit i r Z with
    | none => simp [term,offset,frame_zero]
    | some v =>
      rcases v with _|⟨j,q⟩
      · simp [term,offset,frame_zero]
      rw [term,P.amplitude_eq i hi,offset]
      let a := Stage.decode P.e (P.ref i) q
      let w : Space n := toLp 2 (data P.mesh Z j)
      have he : toLp 2 (fun t => a*(data P.mesh Z j t / Real.sqrt n)) =
          (a/Real.sqrt n) • w := by
        ext; simp [w];ring
      unfold Block.frame
      rw [he,map_smul]
      ext; simp [w,a];ring
  simp [emit,hi,offset,term,frame_zero]

theorem replay (P : Plan n) (t : ℕ) (s : State n) (Z : Fin t → Row n B) :
    let q := P.run t s Z
    q.1.2 = s.2 - Block.frame P.U
      (reproduce P.mesh P.e P.b P.L P.changes P.length t s.1 Z q.2) := by
  induction t generalizing s with
  | zero => simp [run,reproduce,frame_zero]
  | succ t ih =>
    have h := ih ((P.machine B).step (s,Z 0)) (fun j => Z j.succ)
    have ha (x y : Vec n) : Block.frame P.U (x+y) = Block.frame P.U x+Block.frame P.U y := by
      ext i; simp [Block.frame]
    simp only [run,reproduce,Fin.cons_zero,Fin.cons_succ,ha,P.rotate_term]
    rw [← sub_sub]
    exact h

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Encode.Plan

/-! ## Mixed -/

/-! ## Mixed -/

open MeasureTheory ProbabilityTheory Real Set Filter Matrix WithLp
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian

variable {n : ℕ} {x y : Fin n → ℝ} {a b L s D : ℝ}

theorem water_tangent {u r : ℝ} (ha : 0 < a) (hu : 0 ≤ u) (hr : 0 ≤ r) :
    min u a ≤ u*Real.exp (-r) + a*(r-atomRate a u) := by
  rcases hr.eq_or_lt with h|h
  · subst r
    rw [neg_zero,Real.exp_zero,mul_one,zero_sub,mul_neg,←sub_eq_add_neg]
    rw [le_sub_iff_add_le]
    rcases le_or_gt u a with hu'|hu'
    · simp [atomRate,hu']
    rw [atomRate,ite_eq_right hu'.not_ge,min_eq_right hu'.le]
    have hh := Real.log_le_sub_one_of_pos (div_pos (ha.trans hu') ha)
    linarith [mul_le_mul_of_nonneg_left hh ha.le,mul_div_cancel₀ u ha.ne']
  exact (water_atom ha hu h).1

structure Mixing (q : Fin n → Fin n → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ q i j
  rows : ∀ i, ∑ j, q i j = 1
  cols : ∀ j, ∑ i, q i j = 1

theorem Mixing.compare {q : Fin n → Fin n → ℝ} (hq : Mixing q)
    (hy : Oracle y b L) (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hc : (∑ i, r i)/n = L) :
    water y b ≤ (∑ i, (∑ j, q i j*y j)*Real.exp (-r i))/n := by
  have ht (i j : Fin n) :=
    mul_le_mul_of_nonneg_left (water_tangent hy.pos (hy.nonneg j) (hr i)) (hq.nonneg i j)
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun j _ => ht i j
  have hi (f : Fin n → ℝ) : (∑ i, ∑ j, q i j*f j) = ∑ j, f j := by
    rw [Finset.sum_comm];simp_rw [← Finset.sum_mul,hq.cols,one_mul]
  simp only [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib] at hh
  have ht' : (∑ i, ∑ j, q i j*(b*r i)) = b*∑ i, r i := by
    simp_rw [←Finset.sum_mul,hq.rows,one_mul,Finset.mul_sum]
  have hu : ∑ i, ∑ j, q i j*(b*atomRate b (y j)) = b*∑ j, atomRate b (y j) := by
    rw [hi,Finset.mul_sum]
  have hv : ∑ i, ∑ j, q i j*(y j*Real.exp (-r i)) =
      ∑ i, (∑ j, q i j*y j)*Real.exp (-r i) := by simp_rw [←mul_assoc,Finset.sum_mul]
  rw [hi,ht',hu,hv,(div_left_inj₀ hy.dim.ne').mp (hc.trans hy.rate.symm),sub_self,add_zero] at hh
  exact div_le_div_of_nonneg_right hh hy.dim.le

theorem Mixing.transfer {q : Fin n → Fin n → ℝ} (hq : Mixing q)
    (hx : Oracle x a L) {c δ R : ℝ} (hy : Oracle y b (L+R)) (hc : 0 < c)
    (hd : 0 ≤ δ) (hr : 0 ≤ R)
    (hm : ∀ i, (∑ j, q i j*y j) ≤ c*((1-δ)*x i+δ)) :
    water y b ≤ c*Real.exp (-R)*((1-δ)*water x a + δ) := by
  let r := fun i => atomRate a (x i)+R
  have hh (i : Fin n) := rate_nonneg hx.pos (x i)
  have h₁ : (∑ i, r i)/n = L+R := by
    simp only [r,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,add_div,hx.rate,mul_div_cancel_left₀ R hx.dim.ne']
  refine (hq.compare hy r (fun i => add_nonneg (hh i) hr) h₁).trans ?_
  have hi (i : Fin n) : (∑ j, q i j*y j)*Real.exp (-r i) ≤
      c*Real.exp (-R)*((1-δ)*min (x i) a+δ) := by
    refine (mul_le_mul_of_nonneg_right (hm i) (Real.exp_pos _).le).trans ?_
    unfold r
    rw [neg_add,Real.exp_add,(water_atom hx.pos (hx.nonneg i) hx.budget).2]
    have he : Real.exp (-atomRate a (x i)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hh i))
    linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ c*Real.exp (-R)*δ by positivity)]
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => hi i)) hx.dim.le).trans_eq ?_
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,water]
  have hn := hx.dim
  field_simp

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian

/-! ## Normalized -/

open MeasureTheory ProbabilityTheory Real Set Filter Matrix WithLp
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian

variable {n : ℕ} {x y : Fin n → ℝ} {a b L s D : ℝ}

def overlap (U : Rotation n) (i j : Fin n) := (Block.axis U j i)^2

theorem frame_mix (U : Rotation n) : Mixing (overlap U) := by
  refine ⟨fun i j => sq_nonneg _,?_,Block.unit_axis U⟩
  intro i
  let v : Fin n → ℝ := Pi.single i 1
  have hh (j : Fin n) : overlap U i j = (Block.frame U v j)^2 := by
    have hv : lin (Block.axis U j) v = Block.frame U v j := by
      simpa [lin,col,Fintype.sum_prod_type] using
        Block.row_value U j (fun ij : Fin n × Fin 1 => v ij.1) 0
    rw [←hv]
    simp [v,lin,Pi.single_apply,overlap]
  simp only [hh]
  change radiusSq (Block.frame U v) = _
  rw [Encode.frame_norm]
  simp [radiusSq,v,Pi.single_apply,ite_pow]

theorem expectation_directions (U : Rotation n) (y : Fin n → ℝ) (i : Fin n) :
    (∑ j, overlap U i j * y j) =
    quad y (Block.frame U (Pi.single i 1)) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  have hv := Block.row_value U j
    (fun ij : Fin n × Fin 1 => (Pi.single i (1:ℝ) : Fin n → ℝ) ij.1) 0
  simp [lin,col,Fintype.sum_prod_type,Pi.single_apply] at hv
  unfold overlap
  rw [hv,mul_comm]
  have he : (Pi.single i (1:ℝ) : Fin n → ℝ) = (fun r => if r=i then 1 else 0) := by
    ext; simp [Pi.single_apply]
  rw [he]

def scaleTo (y : Fin n → ℝ) (t : ℝ) := fun i => y i/t

theorem target_le (hy : Oracle (scaleTo y b) a L) (hb : 0 < b)
    (hs : 0 < s) (hg : (n:ℝ)*(L+optimum L)/2 ≤ growth y s) :
    distortion y s ≤ b*water (scaleTo y b) a := by
  obtain ⟨t,ht,hh⟩ := hy.matching
  have hu := (hy.variational ht hh).trans hg
  have hv : ∀ i, 0 ≤ y i := fun i => by
    have h := hy.nonneg i
    unfold scaleTo at h
    rw [le_div_iff₀ hb,zero_mul] at h
    exact h
  have hj : t ≤ b*s := by
    by_contra! h
    obtain ⟨i,hi⟩ := hy.exists_pos
    have hn (j : Fin n) : 1+s*y j ≤ 1+t*scaleTo y b j := by
      have he := hv j
      unfold scaleTo
      field_simp; nlinarith
    have hm : 1+s*y i < 1+t*scaleTo y b i := by
      have he : 0 < y i := by
        unfold scaleTo at hi
        rw [lt_div_iff₀ hb,zero_mul] at hi
        exact hi
      unfold scaleTo
      field_simp; nlinarith
    have ha (j) : 0 < 1+s*y j := by have := hv j;positivity
    have hk := Finset.sum_lt_sum (s:=Finset.univ)
      (fun j _ => Real.log_le_log (ha j) (hn j))
      ⟨i,Finset.mem_univ i,Real.log_lt_log (ha i) hm⟩
    unfold growth at hu
    linarith
  rw [←hh,distortion,distortion,←mul_div_assoc,Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) hy.dim.le
  have hm := hv i
  have ha := hy.nonneg i
  rw [←mul_div_assoc,show b*scaleTo y b i = y i by unfold scaleTo;field_simp]
  refine div_le_div_of_nonneg_left hm (by positivity) ?_
  unfold scaleTo
  field_simp;nlinarith

theorem root_transfer (hx : Oracle x a L) (U : Rotation n) {c δ R t : ℝ}
    (hy : ∀ i, 0 ≤ y i) (ht : (∑ i, y i) = t*n)
    (ht' : 0 < t) (hc : 0 < c) (hd : 0 ≤ δ) (hR : 0 ≤ R)
    (hm : ∀ z, quad y (Block.frame U z) ≤ c*((1-δ)*quad x z + δ*radiusSq z))
    (hs : 0 < s) (hg : (n:ℝ)*((L+R)+optimum (L+R))/2 ≤ growth y s) :
    distortion y s ≤ c*Real.exp (-R)*((1-δ)*water x a + δ) := by
  have hy' : ∀ i, 0 ≤ scaleTo y t i := fun i => div_nonneg (hy i) ht'.le
  have ht'' : ∑ i, scaleTo y t i = n := by unfold scaleTo;rw [←Finset.sum_div,ht];field_simp
  obtain ⟨u,hu⟩ := (water_level _ hy' ht'' hx.dim (add_pos_of_pos_of_nonneg hx.budget hR)).exists
  refine (target_le hu ht' hs hg).trans ?_
  have hq (i : Fin n) : (∑ j, overlap U i j*scaleTo y t j) ≤ c/t*((1-δ)*x i+δ) := by
    have hv := hm (Pi.single i 1)
    rw [←expectation_directions U y i] at hv
    simp [quad,radiusSq,Pi.single_apply,ite_pow] at hv
    unfold scaleTo
    simp_rw [← mul_div_assoc,← Finset.sum_div]
    exact (div_le_div_of_nonneg_right hv ht'.le).trans_eq (by ring)
  have hh := (frame_mix U).transfer hx hu (show 0 < c/t by positivity) hd hR hq
  refine (mul_le_mul_of_nonneg_left hh ht'.le).trans_eq ?_
  field_simp

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian

/-! ## Amplification -/

open Real Filter
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Sections
variable {e L X η Y D A c : ℝ} {n M : ℕ}

structure Amplifies (L e Y X D A c : ℝ) (n M : ℕ) : Prop where
  positive : 0 < e
  nonneg : 0 ≤ A
  padding : 0 < (pad L e n:ℝ)
  poolsize : (pool L e n:ℝ)*e ≤ 2*pad L e n
  margin : 1+Real.log (2/e)+A ≤ D
  copies : Y+X ≤ M*(pad L e n*A-c)

theorem Sized.padding (h : Sized L e X n) :
    e*L*n ≤ 2*pad L e n*Real.log (first n) := by
  have hn : 0 < (n:ℝ) := by linarith [h.dim]
  have hp : 0 < Real.log (first n) := by nlinarith [(scales (by linarith [h.dim]) h.t).1.1,h.t]
  have he := h.pos
  have hd : 0 < step e n := by
    unfold step
    have hv : 0 < 1-8*e := by linarith [h.small]
    positivity
  have hh : L/step e n ≤ (steps L e n:ℝ) := by
    unfold steps;push_cast;linarith [Nat.le_ceil (L/step e n)]
  have ht := (mul_le_mul_of_nonneg_left hh he.le).trans (Nat.le_ceil _)
  rw [←mul_div_assoc,div_le_iff₀ hd,step,←mul_div_assoc,le_div_iff₀ hn] at ht
  change e*L*n ≤ pad L e n * (2*(1-8*e)*Real.log (first n)) at ht
  nlinarith [show 0 ≤ pad L e n*e*Real.log (first n) by positivity]

theorem padding (hL : 0 < L) (he : 0 < e) (hu : e ≤ 1/20) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ (pad L e n:ℝ) ∧
      600*L*n ≤ (pad L e n:ℝ)*(e*(first n:ℝ)^(e/2)) := by
  filter_upwards [eventually_sized hL he hu zero_lt_one le_rfl, Test.enough he hu,
    root_limit.eventually (eventually_ge_atTop (8/(e*L))),
    root_limit.eventually (eventually_ge_atTop (3/e))] with n hs hh h₁ h₂
  have h := hs.2
  have ht := h.t
  have hn : 1 ≤ (n:ℝ) := by linarith [h.dim]
  have hp : 0 < (n:ℝ) := by linarith
  have hr : 0 < root n := by linarith
  obtain ⟨hb,hb'⟩ := (scales hn ht).1
  have hb₀ : 0 < Real.log (first n) := by nlinarith
  have hd : root n^4 = Real.log n := (Sections.identities hn).2.2
  have hl : 0 < Real.log n := by rw [←hd];positivity
  have hq := h.padding
  have hw := h.limits.1
  rw [div_le_iff₀ (by positivity)] at h₁ h₂
  have hl' : root n^3 ≤ (n:ℝ) := by
    have hh := Real.log_le_sub_one_of_pos hp
    nlinarith [mul_le_mul_of_nonneg_right ht (pow_nonneg hr.le 3)]
  constructor
  · apply le_of_mul_le_mul_right _ hb₀
    nlinarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (root n)),
      mul_le_mul_of_nonneg_left hl' (by positivity : 0 ≤ e*L)]
  have hv := hh.2
  rw [mul_comm (e/2),←Real.rpow_def_of_pos (show 0 < (first n:ℝ) by unfold first; positivity)] at hv
  have hg : 1200*Real.log (first n) ≤ e*(e*(first n:ℝ)^(e/2)) := by
    have ha : 3 ≤ e*root n^2 := by nlinarith [mul_le_mul_of_nonneg_left ht he.le]
    nlinarith [mul_le_mul_of_nonneg_left hv he.le, mul_le_mul_of_nonneg_right ha (sq_nonneg (root n)),
      congrArg (fun x : ℝ => e*x) hd]
  apply le_of_mul_le_mul_left _ he
  nlinarith [mul_le_mul_of_nonneg_left hg hw.le]

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Sections

namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Sections
variable {e L η : ℝ}

theorem amplification (hL : 0 < L) (he : 0 < e) (hu : e ≤ 1/20)
    (hη : 0 < η) (hη' : η ≤ 1) :
    ∀ᶠ n : ℕ in atTop,
      (∀ d : ℝ, 0 < d → d ≤ 3 →
        Amplifies L e (mass η n + (n:ℝ)^2) (mass η n) (9*Real.log n)
          (8*Real.log n) (2*Real.log n) n (copies₁ L e (mass η n) d n)) ∧
      Amplifies L e (zeroMass L n) (zeroMass L n) (e/4*(first n:ℝ)^(e/2))
        (e/5*(first n:ℝ)^(e/2)) (20*n*L) n (exact₁ L e n) := by
  filter_upwards [eventually_sized hL he hu hη hη',padding hL he hu,Test.enough he hu,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (1+Real.log (2/e))),large 100] with n hs hp hh hv hn
  change 1+Real.log (2/e) ≤ Real.log n at hv
  have hn' : 0 < (n:ℝ) := by linarith
  have hl := Real.log_pos (by linarith : 1 < (n:ℝ))
  have ht := hs.1.limits
  have hu' := ht.1
  have hb : 0 < (first n:ℝ) := by unfold first;positivity
  constructor
  · intro d hd hd'
    refine ⟨he,by positivity,hu',ht.2.2.1,by linarith,?_⟩
    have hm : 3*(n:ℝ)^2 ≤ mass η n := by
      unfold mass;rw [mul_comm 3]
      refine mul_le_mul_of_nonneg_left ((Real.le_log_iff_exp_le (by positivity)).mpr ?_) (sq_nonneg _)
      rw [le_div_iff₀ hη]
      have he' : Real.exp 3 ≤ 27 := by
        rw [show (3:ℝ)=↑(3:ℕ)*1 by norm_num,Real.exp_nat_mul]
        exact (pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9] :
          Real.exp 1 ≤ 3) 3).trans (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_right he' hη.le,one_le_pow₀ (by linarith : (1:ℝ) ≤ n) (n:=3)]
    have ha := (div_le_iff₀ (by positivity : 0 < d*pad L e n*Real.log n)).mp
      (Nat.le_ceil (mass η n/(d*pad L e n*Real.log n)))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (show 7/3*(d*pad L e n*Real.log n) ≤ pad L e n*(8*Real.log n)-2*Real.log n by
        nlinarith [mul_le_mul_of_nonneg_right hd' (show 0 ≤ pad L e n*Real.log n by positivity),
          mul_le_mul_of_nonneg_right hp.1 hl.le]) (Nat.cast_nonneg (copies₁ L e (mass η n) d n)))
    unfold copies₁;linarith
  have hf := hh.2
  rw [mul_comm (e/2),←Real.rpow_def_of_pos hb] at hf
  refine ⟨he,by positivity,hu',ht.2.2.1,by linarith,?_⟩
  have ha := (div_le_iff₀ (by positivity : 0 < e*pad L e n*(first n:ℝ)^(e/2))).mp
    (Nat.le_ceil (12*L*(n:ℝ)^3/(e*pad L e n*(first n:ℝ)^(e/2))))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (show (e*pad L e n*(first n:ℝ)^(e/2))/6 ≤ pad L e n*(e/5*(first n:ℝ)^(e/2))-20*n*L by
      linarith [hp.2]) (Nat.cast_nonneg (exact₁ L e n)))
  unfold exact₁ zeroMass;linarith

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Sections
