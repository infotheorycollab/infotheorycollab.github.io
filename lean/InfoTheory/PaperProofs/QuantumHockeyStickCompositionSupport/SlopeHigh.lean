module
public import InfoTheory.PaperProofs.QuantumHockeyStickCompositionSupport.SlopeFirst

@[expose] public section
/-! Rescaling the exact two-copy secular cubic at the classical root. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

open Filter Topology
namespace Slope

def cubic (e d x : ℝ) :=
  let t := 2+e
  let m := (1-d)*d
  let a := (1+e)*d
  let c := (1-d)^2*e+t*x
  (1-d)^2*(a^2*m+c*(a*(2*t-a)-m*t)+c^2*t)-(m+c)*((m+c)^2+c*(t-4*m))

def linearRest (e d : ℝ) := (-6+18*d-22*d^2+13*d^3-3*d^4)+e*(-3+10*d-13*d^2+8*d^3-2*d^4)
def quadRest (e d : ℝ) := (-12+4*d-4*d^2)+e*(-12+13*d-7*d^2)+e^2*(-3+4*d-2*d^2)

/-- Here u = e/d, y = x/e and v = yd²/e. -/
def scaled (e d u y v : ℝ) :=
  (1-d)^5*(1-u*(1-d))-4*v*(1-d)+
    (-4*(1-2*d+2*d^2-d^3)+u*linearRest e d)*y+
    (-12+4*d+u*quadRest e d)*y^2-u*(2+e)^3*y^3

theorem scaled_identity {e d : ℝ} (he : 0 < e) (hd : 0 < d) (y : ℝ) :
    cubic e d (e*y) = e^2*d*scaled e d (e/d) y (y*d^2/e) := by
  unfold cubic scaled linearRest quadRest
  dsimp
  field_simp
  ring

theorem scaled_limit {d y : ℝ → ℝ} {a b z : ℝ} (hd : Near d a) (hu : Near (fun e => e/d e) 0)
    (hy : Near y b) (hv : Near (fun e => y e * d e^2/e) z) :
    Near (fun e => scaled e (d e) (e/d e) (y e) (y e*d e^2/e))
      ((1-a)^5-4*z*(1-a)-4*(1-2*a+2*a^2-a^3)*b+(-12+4*a)*b^2) := by
  have h : Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ =>
      scaled p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
    unfold scaled linearRest quadRest
    fun_prop
  have hh := h.continuousAt.tendsto.comp
    (vanishes.prodMk_nhds (hd.prodMk_nhds (hu.prodMk_nhds (hy.prodMk_nhds hv))))
  simpa [Function.comp_def,scaled,sub_eq_add_neg,neg_mul,add_assoc] using hh

def cross (u : ℝ) := (Real.sqrt ((1+u)^2+3)-(1+u))/6

theorem cross_facts {u : ℝ} (hu : 0 ≤ u) :
    0 < cross u ∧ 1-4*(1+u)*cross u-12*cross u^2=0 := by
  have hs := Real.sq_sqrt (by positivity : 0 ≤ (1+u)^2+3)
  have hn := Real.sqrt_nonneg ((1+u)^2+3)
  unfold cross
  constructor <;> nlinarith

theorem cross_strict {u v : ℝ} (hu : 0 ≤ u) (hv : u < v) : cross v < cross u := by
  obtain ⟨h1,h2⟩ := cross_facts hu
  obtain ⟨h3,h4⟩ := cross_facts (hu.trans hv.le)
  by_contra! h
  nlinarith [mul_pos (sub_pos.mpr hv) h3,mul_nonneg hu (sub_nonneg.mpr h)]

theorem cross_examples : cross 0 = 1/6 ∧ cross (1^2) = (Real.sqrt 7 - 2)/6 := by
  norm_num [cross,show Real.sqrt 4 = 2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
end Slope

open Lean in
run_cmd do
  for n in #[``Slope.scaled_identity, ``Slope.scaled_limit, ``Slope.cross_strict] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Crossover and higher-additive asymptotics from monotone comparison with the cubic. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

open Filter Topology
namespace Slope
variable {e d p q w z c l : ℝ}

private theorem mul_neg_iff_of_pos_left {a b : ℝ} (ha : 0 < a) : a*b<0 ↔ b<0 := by
  simpa using (mul_lt_mul_iff_right₀ ha (b := b) (c := 0))

theorem cubic_compare (he : 0 < e)
    (h : Family (1+e) (1-d) p q w z) (hl : 0 < l)
    (hr : binomialS 2 p q w z l = 1/(1-d)^2) (hc : 0 ≤ c) :
    (0 < cubic e d c ↔ c < l - excessRoot (1+e) (1-d)) ∧
      (cubic e d c < 0 ↔ l - excessRoot (1+e) (1-d) < c) := by
  let r := excessRoot (1+e) (1-d)+c
  let m := p*q
  let a := p*z+q*w
  let N := a^2*m+r*(a*(2-a)-m)+r^2
  let D := (m+r)*((m+r)^2+r*(1-4*m))
  have hs := h.hs
  have hm := mul_pos h.hp h.hq
  have h4 : 0 ≤ 1-4*m := by unfold m;nlinarith [h.hpq,sq_nonneg (p-q)]
  have h0 : 0 < r := by
    unfold r excessRoot
    rw [add_sub_cancel_left]
    positivity
  have hD : 0 < D := by unfold D;change 0 < m at hm;positivity
  have hN : binomialS 2 p q w z r = N/D :=
    two_rational h.hp h.hq h0 h.hpq h.hwz
  have hid : cubic e d c = (2+e)^3 * ((1-d)^2*N-D) := by
    unfold cubic N D a m r excessRoot
    dsimp
    rw [h.hm,h.ha]
    field_simp
    ring
  have hdec := resolvent_decreases (copies_pos 2 h.hp h.hq) (copies_pos 2 h.hw h.hz)
  rw [← copies_resolvent] at hr hN
  have h1 := hdec.lt_iff_gt hl.le h0.le
  have h2 := hdec.lt_iff_gt h0.le hl.le
  rw [hr,hN,div_lt_div_iff₀ (by positivity) hD] at h1
  rw [hr,hN,div_lt_div_iff₀ hD (by positivity)] at h2
  rw [hid,mul_pos_iff_of_pos_left (by positivity : 0 < (2+e)^3),
    mul_neg_iff_of_pos_left (by positivity : 0 < (2+e)^3)]
  unfold r at h1 h2
  constructor <;> constructor <;> intro H
  · linarith [(h1.mp (by linarith))]
  · linarith [(h1.mpr (by linarith))]
  · linarith [(h2.mp (by linarith))]
  · linarith [(h2.mpr (by linarith))]

def Excess (d x : ℝ → ℝ) :=
  ∀ᶠ e in Small, ∃ p q w z l,
    Family (1+e) (1-d e) p q w z ∧ 0 < l ∧
      binomialS 2 p q w z l = 1/(1-d e)^2 ∧ x e = l-excessRoot (1+e) (1-d e)

theorem normalize {d x y : ℝ → ℝ} (hx : Excess d x) (hy : ∀ e, 0 ≤ y e) :
    ∀ᶠ e in Small,
    (0 < scaled e (d e) (e/d e) (y e) (y e*d e^2/e) ↔ y e < x e/e) ∧
    (scaled e (d e) (e/d e) (y e) (y e*d e^2/e) < 0 ↔ x e/e < y e) := by
  filter_upwards [positive,hx] with e he hh
  obtain ⟨p,q,w,z,l,h,hl,hr,heq⟩ := hh
  have hd : 0 < d e := by linarith [h.hu]
  have hp : 0 < e^2*d e := by positivity
  have hu := cubic_compare he h hl hr (mul_nonneg he.le (hy e))
  rw [scaled_identity he hd,mul_pos_iff_of_pos_left hp,mul_neg_iff_of_pos_left hp] at hu
  rw [heq,lt_div_iff₀ he,div_lt_iff₀ he,mul_comm (y e) e]
  exact hu

theorem cross_limit {d x : ℝ → ℝ} {u : ℝ} (hx : Excess d x) (hd : Near d 0)
    (hr : Near (fun e => e/d e) 0) (hu : Near (fun e => d e^2/e) u) (hu0 : 0 ≤ u) :
    Near (fun e => x e/e) (cross u) := by
  have h (b : ℝ) : Near (fun e => scaled e (d e) (e/d e) b (b*d e^2/e))
      (1-4*(1+u)*b-12*b^2) := by
    have h0 : Near (fun e => b*d e^2/e) (b*u) := by
      apply (hu.const_mul b).congr'
      filter_upwards with e
      ring
    convert scaled_limit hd hr (y := fun _ => b) tendsto_const_nhds h0 using 1
    ring
  obtain ⟨hc,he⟩ := cross_facts hu0
  apply tendsto_order.2
  constructor
  · intro b hb
    let v := max b 0
    have h0 : 0 ≤ v := le_max_right _ _
    have h1 : v < cross u := max_lt hb hc
    have h2 : 0 < 1-4*(1+u)*v-12*v^2 := by
      nlinarith [mul_nonneg hu0 (sub_nonneg.mpr h1.le)]
    filter_upwards [normalize hx (fun _ => h0),(h v).eventually (lt_mem_nhds h2)]
      with e he1 he2
    exact lt_of_le_of_lt (le_max_left b 0) (he1.1.mp he2)
  · intro b hb
    have h0 := hc.trans hb
    have h2 : 1-4*(1+u)*b-12*b^2 < 0 := by
      nlinarith [mul_nonneg hu0 (sub_nonneg.mpr hb.le)]
    filter_upwards [normalize hx (fun _ => h0.le),(h b).eventually (gt_mem_nhds h2)]
      with e he1 he2
    exact he1.2.mp he2
end Slope

open Lean in
run_cmd do
  for n in #[``Slope.cubic_compare, ``Slope.cross_limit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Second crossover scale when the additive budget dominates the square root. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

open Filter Topology
namespace Slope

theorem high_limit {d x : ℝ → ℝ} {a : ℝ} (hx : Excess d x) (hd : Near d a)
    (ha : a < 1) (hr : Near (fun e => e/d e^2) 0) :
    Near (fun e => x e/e/(e/d e^2)) ((1-a)^4/4) := by
  have hp : ∀ᶠ e in Small, 0 < d e := by
    filter_upwards [hx] with e he
    obtain ⟨p,q,w,z,l,h,_⟩ := he
    linarith [h.hu]
  have hu : Near (fun e => e/d e) 0 := by
    have h := hr.mul hd
    rw [zero_mul] at h
    apply h.congr'
    filter_upwards [hp] with e he
    field_simp
  let y (b e : ℝ) := b * max (e/d e^2) 0
  have h (b : ℝ) (hb : 0 ≤ b) :
      ∀ᶠ e in Small, (0 < (1-a)^5-4*b*(1-a) → b < x e/e/(e/d e^2)) ∧
        ((1-a)^5-4*b*(1-a) < 0 → x e/e/(e/d e^2) < b) := by
    have hy : Near (y b) 0 := by
      simpa [y] using (hr.max (tendsto_const_nhds (x := (0:ℝ)))).const_mul b
    have hv : Near (fun e => y b e*d e^2/e) b := by
      apply tendsto_const_nhds.congr'
      filter_upwards [positive,hp] with e he hd'
      unfold y
      rw [max_eq_left (by positivity : 0 ≤ e/d e^2)]
      field_simp
    have hs := scaled_limit hd hu hy hv
    simp only [mul_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,add_zero] at hs
    have ht := normalize hx (y := y b) (fun _ => mul_nonneg hb (le_max_right _ _))
    apply Eventually.and
    · by_cases hh : 0 < (1-a)^5-4*b*(1-a)
      · filter_upwards [positive,hp,ht,hs.eventually (lt_mem_nhds hh)] with e he hd' heq he'
        intro _
        have h0 : 0 < e/d e^2 := by positivity
        rw [lt_div_iff₀ h0]
        simpa [y,max_eq_left h0.le] using heq.1.mp he'
      · exact Eventually.of_forall fun _ h' => False.elim (hh h')
    · by_cases hh : (1-a)^5-4*b*(1-a) < 0
      · filter_upwards [positive,hp,ht,hs.eventually (gt_mem_nhds hh)] with e he hd' heq he'
        intro _
        have h0 : 0 < e/d e^2 := by positivity
        rw [div_lt_iff₀ h0]
        simpa [y,max_eq_left h0.le] using heq.2.mp he'
      · exact Eventually.of_forall fun _ h' => False.elim (hh h')
  have ha' := sub_pos.mpr ha
  have ha0 : 0 < (1-a)^4/4 := by positivity
  apply tendsto_order.2
  constructor
  · intro b hb
    have ht := max_lt hb ha0
    filter_upwards [h _ (le_max_right b 0)] with e he
    exact lt_of_le_of_lt (le_max_left b 0) (he.1 (by nlinarith [mul_pos (sub_pos.mpr ht) ha']))
  · intro b hb
    filter_upwards [h _ (ha0.trans hb).le] with e he
    exact he.2 (by nlinarith [mul_pos (sub_pos.mpr hb) ha'])
end Slope

open Lean in
run_cmd do
  for n in #[``Slope.high_limit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end
