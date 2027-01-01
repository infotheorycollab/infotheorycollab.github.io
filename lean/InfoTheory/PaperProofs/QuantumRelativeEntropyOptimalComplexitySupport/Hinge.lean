module
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Theorem 6(c). A finite affine combination of log tests approximates
the hinge uniformly on the whole positive half-line. -/
@[expose] public section
noncomputable section
open Real Finset
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Hinge

abbrev Param := Set.Ioo (0:ℝ) (1/2)
def test (x : ℝ) (u : Param) := -log (1+u.val*(x-1))
def y (x : ℝ) := (x-1)/(1+(x-1)/4)
def hinge (t : ℝ) := max 0 (-t) / (1+max 0 (-t)/4)

inductive Plan where
  | const (a : ℝ)
  | ask (u : Param)
  | add (p q : Plan)
  | scale (a : ℝ) (p : Plan)

def Plan.run (g : Param → ℝ) : Plan → ℝ
  | .const a => a
  | .ask u => g u
  | .add p q => p.run g + q.run g
  | .scale a p => a * p.run g

def Near (f : ℝ → ℝ) := ∀ ε : ℝ, 0 < ε →
  ∃ p : Plan, ∀ x : ℝ, 0 ≤ x → |p.run (test x) - f x| ≤ ε

lemma Near.const (a : ℝ) : Near (fun _ => a) := fun _ h =>
  ⟨.const a, fun _ _ => by simpa [Plan.run] using h.le⟩

lemma Near.ask (u : Param) : Near (fun x => test x u) := fun _ h =>
  ⟨.ask u, fun _ _ => by simpa [Plan.run] using h.le⟩

lemma Near.add {f g : ℝ → ℝ} (hf : Near f) (hg : Near g) : Near (fun x => f x + g x) := by
  intro ε he
  obtain ⟨p,hp⟩ := hf (ε/2) (by positivity)
  obtain ⟨q,hq⟩ := hg (ε/2) (by positivity)
  refine ⟨.add p q,fun x hx => ?_⟩
  rw [Plan.run,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add (hp x hx) (hq x hx)).trans_eq (by ring))

lemma Near.scale {f : ℝ → ℝ} (hf : Near f) (a : ℝ) : Near (fun x => a*f x) := by
  intro ε he
  obtain ⟨p,hp⟩ := hf (ε/(|a|+1)) (by positivity)
  refine ⟨.scale a p,fun x hx => ?_⟩
  rw [Plan.run,← mul_sub,abs_mul]
  have hu := (le_div_iff₀ (by positivity)).mp (hp x hx)
  linarith only [hu,abs_nonneg (p.run (test x)-f x)]

lemma Near.sum {f : ℕ → ℝ → ℝ} (n : ℕ) (hf : ∀ i < n, Near (f i)) :
    Near (fun x => ∑ i ∈ range n, f i x) := by
  induction n with
  | zero => simpa using Near.const 0
  | succ n ih =>
    simp only [sum_range_succ]
    exact (ih (fun i hi => hf i (by omega))).add (hf n (by omega))

lemma Near.limit {f : ℝ → ℝ} (h : ∀ ε : ℝ, 0 < ε →
    ∃ g, Near g ∧ ∀ x : ℝ, 0 ≤ x → |g x - f x| ≤ ε) : Near f := by
  intro ε he
  obtain ⟨g,hg,h'⟩ := h (ε/2) (by positivity)
  obtain ⟨p,hp⟩ := hg (ε/2) (by positivity)
  refine ⟨p,fun x hx => (abs_sub_le _ (g x) _).trans ?_⟩
  linarith only [hp x hx,h' x hx]

lemma compact {x : ℝ} (hx : 0 ≤ x) : |y x| ≤ 4 ∧ hinge (y x) = max 0 (1-x) := by
  have hd : 0 < 1+(x-1)/4 := by linarith
  unfold hinge y
  constructor
  · rw [abs_le,le_div_iff₀ hd,div_le_iff₀ hd];constructor <;> linarith
  rcases le_total x 1 with h|h
  · rw [max_eq_right (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)),
      max_eq_right (by linarith : 0 ≤ 1-x)]
    rw [div_eq_iff (by have := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hd.le;linarith)]
    have ht := div_mul_cancel₀ (x-1) hd.ne'
    generalize (x-1)/(1+(x-1)/4) = z at ht ⊢
    linear_combination -ht
  · rw [max_eq_left (neg_nonpos.mpr (div_nonneg (sub_nonneg.mpr h) hd.le)),
      max_eq_left (by linarith : 1-x ≤ 0),zero_div]

lemma near_log {h : ℝ} (hh : 0 < h) (hu : h ≤ 1/8) :
    Near (fun x => -log (1-h*y x)) := by
  let a : Param := ⟨1/4,by constructor <;> norm_num⟩
  let b : Param := ⟨1/4-h,by constructor <;> linarith⟩
  intro ε he
  refine ⟨.add (.ask b) (.scale (-1) (.ask a)),fun x hx => ?_⟩
  have hd : 0 < 1+(x-1)/4 := by linarith
  have ht : 0 < 1+(1/4-h)*(x-1) := by nlinarith
  have eq : 1-h*y x = (1+(1/4-h)*(x-1))/(1+(x-1)/4) := by
    unfold y
    rw [eq_div_iff hd.ne',sub_mul,mul_assoc,div_mul_cancel₀ _ hd.ne']
    ring
  simp only [Plan.run,test,a,b,eq,log_div ht.ne' hd.ne',
    show (1:ℝ)/4*(x-1)=(x-1)/4 by ring]
  ring_nf
  simpa using he.le

lemma taylor (n : ℕ) {h x : ℝ} (hh : 0 < h) (hu : h ≤ 1/8) (hx : 0 ≤ x) :
    |(∑ i ∈ range n, (h*y x)^(i+1)/(i+1)) + log (1-h*y x)| ≤ 2*(4*h)^(n+1) := by
  have hb : |h*y x| ≤ 4*h := by
    rw [abs_mul,abs_of_pos hh,mul_comm h]
    exact mul_le_mul_of_nonneg_right (compact hx).1 hh.le
  apply (abs_log_sub_add_sum_range_le (show |h*y x| < 1 by linarith) n).trans
  rw [div_le_iff₀ (by linarith : 0 < 1-|h*y x|)]
  apply (pow_le_pow_left₀ (abs_nonneg _) hb _).trans
  nlinarith only [show |h*y x| ≤ 1/2 by linarith,show 0 ≤ (4*h)^(n+1) by positivity]

lemma monomial (n : ℕ) : Near (fun x => (y x)^n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa using Near.const 1
    | succ m =>
      apply Near.limit
      intro ε he
      let C := 2*((m:ℝ)+1)*4^(m+2)
      have hc : 0 < C := by unfold C;positivity
      let h := min (1/8) (ε/C)
      have hh : 0 < h := by unfold h;positivity
      have hu : h ≤ 1/8 := min_le_left _ _
      have hb := (le_div_iff₀ hc).mp (show h ≤ ε/C from min_le_right _ _)
      let T := fun i : ℕ => fun x => (h*y x)^(i+1)/(i+1)
      have hT : Near (fun x => ∑ i ∈ range m, T i x) := by
        apply Near.sum
        intro i hi
        have hf := (ih (i+1) (by omega)).scale (h^(i+1)/(i+1))
        simpa only [T,mul_pow,div_mul_eq_mul_div] using hf
      let A := ((m:ℝ)+1)/h^(m+1)
      have ha : 0 < A := by unfold A;positivity
      refine ⟨_,((near_log hh hu).add (hT.scale (-1))).scale A,fun x hx => ?_⟩
      have ht := taylor (m+1) hh hu hx
      rw [sum_range_succ] at ht
      have heq : A*T m x = y x^(m+1) := by unfold A T;rw [mul_pow];field_simp
      calc
        _ = A * |(∑ i ∈ range m, T i x) + T m x + log (1-h*y x)| := by
          rw [← abs_of_pos ha, ← abs_mul,abs_of_pos ha,abs_eq_abs]
          right
          linear_combination heq
        _ ≤ A * (2*(4*h)^(m+2)) := mul_le_mul_of_nonneg_left ht ha.le
        _ = h*C := by unfold A C;rw [mul_pow,show h^(m+2)=h^(m+1)*h by ring];field_simp
        _ ≤ ε := hb

theorem hinge_near : Near (fun x => max 0 (1-x)) := by
  apply Near.limit
  intro ε he
  have hc : Continuous hinge := by
    unfold hinge
    exact Continuous.div (by fun_prop) (by fun_prop)
      (fun t => by have := le_max_left (0:ℝ) (-t);linarith)
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-4) 4 hinge hc.continuousOn ε he
  refine ⟨fun x => p.eval (y x),?_,fun x hx => ?_⟩
  · simp only [Polynomial.eval_eq_sum_range]
    exact Near.sum _ (f:=fun i x => p.coeff i * y x ^ i) fun i _ =>
      (monomial i).scale _
  · rw [← (compact hx).2]
    exact (hp _ (abs_le.mp (compact hx).1)).le

def Plan.sensitivity : Plan → ℝ
  | .const _ => 0
  | .ask _ => 1
  | .add p q => p.sensitivity + q.sensitivity
  | .scale a p => |a| * p.sensitivity

lemma Plan.sens_nn (p : Plan) : 0 ≤ p.sensitivity := by
  induction p <;> simp only [sensitivity] <;> positivity

def Plan.calls : Plan → Finset Param
  | .const _ => ∅
  | .ask u => {u}
  | .add p q => p.calls ∪ q.calls
  | .scale _ p => p.calls

lemma Plan.robust (p : Plan) (g h : Param → ℝ) (δ : ℝ)
    (ha : ∀ u ∈ p.calls, |g u - h u| ≤ δ) :
    |p.run g - p.run h| ≤ δ*p.sensitivity := by
  induction p with
  | const => simp [run,sensitivity]
  | ask u => simpa [run,sensitivity] using ha u (by simp [calls])
  | add p q ih jh =>
    rw [run,run,sensitivity,add_sub_add_comm,mul_add]
    exact (abs_add_le _ _).trans (add_le_add
      (ih (fun u hu => ha u (mem_union_left _ hu)))
      (jh (fun u hu => ha u (mem_union_right _ hu))))
  | scale a p ih =>
    rw [run,run,sensitivity,← mul_sub,abs_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ih ha) (abs_nonneg _)

variable {d : ℕ}

def average (x : Fin d → ℝ) (f : ℝ → ℝ) := (∑ i, f (x i))/d

lemma Plan.average_run (p : Plan) (hd : 0 < d) (x : Fin d → ℝ) :
    p.run (fun u => average x (fun t => test t u)) = average x (fun t => p.run (test t)) := by
  induction p with
  | const a =>
    simp [run,average]
    field_simp
  | ask => rfl
  | add p q ih jh =>
    rw [run,ih,jh]
    simp only [average,run,sum_add_distrib,add_div]
  | scale a p ih =>
    rw [run,ih]
    simp only [average,run,← mul_sum,mul_div_assoc]

theorem uniform_reduction {ε : ℝ} (he : 0 < ε) :
    ∃ (p : Plan) (δ : ℝ), 0 < δ ∧ ∀ {n : ℕ}, 0 < n → ∀ (x : Fin n → ℝ), (∀ i, 0 ≤ x i) →
      ∀ g : Param → ℝ, (∀ u ∈ p.calls, |g u - average x (fun t => test t u)| ≤ δ) →
        |p.run g - average x (fun t => max 0 (1-t))| ≤ ε := by
  obtain ⟨p,hp⟩ := hinge_near (ε/2) (by positivity)
  have hs := p.sens_nn
  let δ := ε/2/(p.sensitivity+1)
  have hδ : 0 < δ := by unfold δ;positivity
  refine ⟨p,δ,hδ,?_⟩
  intro n hn x hx g hg
  have hr := p.robust _ _ δ hg
  rw [p.average_run hn x] at hr
  have hh : δ*p.sensitivity ≤ ε/2 := by
    have h := div_mul_cancel₀ (ε/2) (by positivity : p.sensitivity+1 ≠ 0)
    unfold δ at *
    linarith only [h,hδ]
  apply (abs_sub_le _ _ _).trans ((add_le_add (hr.trans hh) ?_).trans_eq
    (show ε/2+ε/2=ε by ring))
  rw [average,average,← sub_div,← sum_sub_distrib,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ))]
  apply (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr
  apply (abs_sum_le_sum_abs _ _).trans
  exact (sum_le_sum (s:=univ) (fun i _ => hp (x i) (hx i))).trans_eq (by simp [mul_comm])

/-- The eigenvalue lists of the embedded states, with the known flag last. -/
def a (d : ℕ) (p : ℝ) : Option (Fin d) → ℝ
  | none => 1-p
  | some _ => p/d
def b (x : Fin d → ℝ) (q : ℝ) (u : Param) : Option (Fin d) → ℝ
  | none => 1-q
  | some i => q/d*(1+u.val*(x i-1))

def binary (p q : ℝ) := (1-p)*log ((1-p)/(1-q)) + p*log (p/q)
def kl (x : Fin d → ℝ) (p q : ℝ) (u : Param) :=
  ∑ i, a d p i * log (a d p i / b x q u i)

lemma mix_lower (u : Param) {x : ℝ} (hx : 0 ≤ x) : 1/2 ≤ 1+u.val*(x-1) := by
  linarith [mul_nonneg hx u.property.1.le,u.property.2]

lemma normalized (x : Fin d → ℝ) (hd : 0 < d) (h : ∑ i, x i = d)
    (p q : ℝ) (u : Param) : (∑ i, a d p i) = 1 ∧ (∑ i, b x q u i) = 1 := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [Fintype.sum_option,Fintype.sum_option]
  simp only [a,b,← mul_sum,sum_add_distrib,sum_sub_distrib,h,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]
  constructor <;> field_simp <;> ring

lemma valid (x : Fin d → ℝ) (hd : 0 < d) (hx : ∀ i, 0 ≤ x i)
    {p κ : ℝ} (hp : 0 < p) (hp' : p ≤ 1/2) (hk : 2 ≤ κ)
    (u : Param) (i : Option (Fin d)) :
    0 < a d p i ∧ a d p i ≤ κ*b x (2*p/κ) u i := by
  have hk' : 0 < κ := by linarith
  cases i with
  | none =>
    simp only [a,b]
    rw [mul_sub, mul_div_cancel₀ _ hk'.ne']
    constructor <;> linarith
  | some j =>
    simp only [a,b]
    have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
    refine ⟨by positivity,?_⟩
    field_simp
    linarith [mix_lower u (hx j)]

lemma decomposition (x : Fin d → ℝ) (hd : 0 < d) (hx : ∀ i, 0 ≤ x i)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (u : Param) :
    kl x p q u = binary p q + p*average x (fun t => test t u) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  unfold kl
  rw [Fintype.sum_option]
  simp only [a,b,binary,average,test,add_assoc]
  congr 1
  calc
    _ = ∑ i, (p/d*log (p/q) + p/d*(-log (1+u.val*(x i-1)))) := by
      apply sum_congr rfl
      intro i _
      have hm : 0 < 1+u.val*(x i-1) := by linarith [mix_lower u (hx i)]
      rw [show p/d/(q/d*(1+u.val*(x i-1)))=p/q/(1+u.val*(x i-1)) by field_simp,
        log_div (by positivity) hm.ne']
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_const, card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
      field_simp

theorem rare_block {η : ℝ} (hη : 0 < η) :
    ∃ (plan : Plan) (e : ℝ), 0 < e ∧ ∀ {n : ℕ}, 0 < n → ∀ (x : Fin n → ℝ),
      (∀ i, 0 ≤ x i) → ∑ i, x i = n → ∀ κ ε : ℝ, 2 ≤ κ → 0 < ε → ε ≤ e/2 →
      let p := ε/e
      let q := 2*p/κ
      (∀ u, (∑ i, a n p i) = 1 ∧ (∑ i, b x q u i) = 1 ∧
        ∀ i, 0 < a n p i ∧ a n p i ≤ κ*b x q u i) ∧
      ∀ g : Param → ℝ, (∀ u ∈ plan.calls, |g u - kl x p q u| ≤ ε) →
        |plan.run (fun u => (g u - binary p q)/p) - average x (fun t => max 0 (1-t))| ≤ η := by
  obtain ⟨plan,e,he,hplan⟩ := uniform_reduction hη
  refine ⟨plan,e,he,?_⟩
  intro n hn x hx hs κ ε hk hε hε' p q
  have hk' : 0 < κ := by linarith
  have hp : 0 < p := by unfold p; positivity
  have hp' : p ≤ 1/2 := (div_le_iff₀ he).mpr (by linarith)
  have hq : 0 < q := by unfold q; positivity
  constructor
  · intro u
    have h := normalized x hn hs p q u
    exact ⟨h.1,h.2,valid x hn hx hp hp' hk u⟩
  intro g hg
  apply hplan hn x hx
  intro u hu
  have h := hg u hu
  rw [decomposition x hn hx hp hq] at h
  rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp,show e*p=ε by
    unfold p;field_simp]
  rwa [sub_sub]

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Hinge
end
