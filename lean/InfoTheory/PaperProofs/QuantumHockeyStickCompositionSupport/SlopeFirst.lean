module
public import InfoTheory.PaperProofs.QuantumHockeyStickCompositionSupport.Dimension

@[expose] public section
/-! A global rational majorant for the dimension-free rank-one moment optimization. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

namespace Slope
variable {r c x : ℝ}

def nu (r c : ℝ) := c*(1-c)/(2*(r+c)^2*(r+1))
def mu (r c : ℝ) := c*(r+1)^2/(r+c)^2 - nu r c*(r+1)^2
def lam (r c : ℝ) := r^2*((1-c)/(r+c)^2+nu r c)

theorem nu_pos (hr : 0 < r) (hc : 0 < c) (hu : c < 1) : 0 < nu r c :=
  div_pos (mul_pos hc (sub_pos.mpr hu)) (by positivity)

theorem weights (hr : 0 < r) (hc : 0 < c) (hu : c < 1) :
    0 < lam r c ∧ 0 < mu r c ∧ lam r c+mu r c=1+nu r c := by
  have hn := nu_pos hr hc hu
  have hs := sub_pos.mpr hu
  refine ⟨by unfold lam;positivity,?_,?_⟩
  · have he : mu r c = c*(r+1)*(2*r+1+c)/(2*(r+c)^2) := by
      unfold mu nu
      field_simp
      ring
    rw [he]
    positivity
  unfold lam mu nu
  field_simp
  ring

theorem tangent (hr : 0 < r) (hc : 0 < c) (hx : 0 ≤ x) :
    lam r c + mu r c * (x/(x+1)) + nu r c*x - x/(x+c) =
    (x-r)^2*(nu r c*x+c*((1-c)/(r+c)^2+nu r c))/((x+1)*(x+c)) := by
  unfold lam mu nu
  field_simp
  ring

theorem moment_bound {ι : Type} [Fintype ι] (w p : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 ≤ p i)
    (hr : 0 < r) (hc : 0 < c) (hu : c < 1)
    {R η : ℝ} (hR : 0 ≤ R) (hb : ∀ i, p i ≤ R)
    (h1 : ∑ i, w i ≤ 2*r+1-R+η) (h2 : ∑ i, w i * (p i/(p i+1)) ≤ 2*r-R+η) :
    R + ∑ i, w i*(p i/(p i+c)) ≤
      2*r + (2*r)*(1-c)/(2*r+2*c) - nu r c * (R-r)^2 + (1+nu r c*(1+R))*η := by
  have hn := nu_pos hr hc hu
  obtain ⟨hl,hm,he⟩ := weights hr hc hu
  have hi (i : ι) : w i*(p i/(p i+c)) ≤
      (lam r c+nu r c*R)*w i + mu r c*(w i*(p i/(p i+1))) := by
    have h0 := hp i
    have h3 : 0 ≤ lam r c + mu r c * (p i/(p i+1)) + nu r c*p i - p i/(p i+c) := by
      rw [tangent hr hc h0]
      have h4 := sub_pos.mpr hu
      positivity
    have h4 := mul_le_mul_of_nonneg_left (hb i) hn.le
    linarith [mul_nonneg (hw i) h3,mul_le_mul_of_nonneg_left h4 (hw i)]
  have h3 := sum_le_sum (s := univ) fun i _ => hi i
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at h3
  apply le_trans (add_le_add (le_refl R) (h3.trans (add_le_add
    (mul_le_mul_of_nonneg_left h1 (by positivity)) (mul_le_mul_of_nonneg_left h2 hm.le))))
  apply le_of_eq
  have id : lam r c*(r+1) + mu r c*r + nu r c*r*(r+1) =
      r + (2*r)*(1-c)/(2*r+2*c) := by
    unfold lam mu nu
    field_simp
    ring
  linarith [congrArg ((η+r-R)*·) he]
end Slope

open Lean in
run_cmd do
  for n in #[``Slope.tangent, ``Slope.moment_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Sharp slope root, uniqueness, strict monotonicity and large-budget limit. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

open Filter Topology
namespace Slope
variable {κ k τ c d : ℝ}

def equation (κ k τ c : ℝ) := (c+τ)*(κ+2*c)-k*κ*(1-c)
def linear (κ k τ : ℝ) := (k+1)*κ+2*τ
def root (κ k τ : ℝ) :=
  (-linear κ k τ+Real.sqrt ((linear κ k τ)^2 + 8*κ*(k-τ)))/4

theorem equation_lt (hκ : 0 < κ) (hτ : 0 ≤ τ) (hk : τ < k)
    (hc : 0 ≤ c) (hcd : c < d) : equation κ k τ c < equation κ k τ d := by
  have hk0 := hτ.trans_lt hk
  have he : equation κ k τ d-equation κ k τ c =
      (d-c)*(2*(c+d)+(k+1)*κ+2*τ) := by unfold equation;ring
  have hd := hc.trans_lt hcd
  rw [← sub_pos,he]
  have h0 := sub_pos.mpr hcd
  positivity

theorem root_properties (hκ : 0 < κ) (hτ : 0 ≤ τ) (hk : τ < k) :
    0 < root κ k τ ∧ root κ k τ < (k-τ)/(k+1) ∧
      (∀ c, 0 ≤ c → (equation κ k τ c=0 ↔ c=root κ k τ)) := by
  let r := root κ k τ
  have hk0 := hτ.trans_lt hk
  have h0 := sub_pos.mpr hk
  have hl : 0 < linear κ k τ := by unfold linear;positivity
  let D := (linear κ k τ)^2 + 8*κ*(k-τ)
  have hs : Real.sqrt D ^ 2 = D := Real.sq_sqrt (by unfold D;positivity)
  have hD : (linear κ k τ)^2 < D := lt_add_of_pos_right _ (by positivity)
  have hr : 0 < r := by
    change 0 < (-linear κ k τ + Real.sqrt D)/4
    nlinarith [Real.sqrt_nonneg D]
  have he : equation κ k τ r = 0 := by
    change equation κ k τ ((-linear κ k τ + Real.sqrt D)/4)=0
    unfold equation
    have hs' : Real.sqrt D ^ 2 = (linear κ k τ)^2+8*κ*(k-τ) := hs
    unfold linear at hs' ⊢
    linear_combination hs'/8
  refine ⟨hr,?_,?_⟩
  · change r < _
    rw [lt_div_iff₀ (by positivity : 0 < k+1)]
    apply lt_of_mul_lt_mul_left _ hκ.le
    unfold equation at he
    linarith [mul_pos hr (add_pos_of_pos_of_nonneg hr hτ)]
  intro c hc
  change equation κ k τ c=0 ↔ c=r
  constructor
  · intro hc'
    rcases lt_trichotomy c r with h|h|h
    · linarith [equation_lt hκ hτ hk hc h]
    · exact h
    linarith [equation_lt hκ hτ hk hr.le h]
  · rintro rfl
    exact he

theorem root_equation (hκ : 0 < κ) (hτ : 0 ≤ τ) (hk : τ < k) :
    equation κ k τ (root κ k τ) = 0 :=
  ( (root_properties hκ hτ hk).2.2 _ (root_properties hκ hτ hk).1.le).mpr rfl

theorem root_mono (hκ : 0 < κ) (hτ : 0 ≤ τ) (hk : τ < k) (h : κ < d) :
    root κ k τ < root d k τ := by
  obtain ⟨hr,hu,_⟩ := root_properties hκ hτ hk
  have h1 := root_equation hκ hτ hk
  have h2 := root_equation (hκ.trans h) hτ hk
  have hk0 := hτ.trans_lt hk
  rw [lt_div_iff₀ (by positivity : 0 < k+1)] at hu
  have h3 : equation d k τ (root κ k τ) < 0 := by
    unfold equation at h1 ⊢
    linarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hu)]
  by_contra! he
  rcases he.eq_or_lt with he|he
  · rw [he] at h2
    linarith
  linarith [equation_lt (hκ.trans h) hτ hk (root_properties (hκ.trans h) hτ hk).1.le he]

theorem root_limit (hτ : 0 ≤ τ) (hk : τ < k) :
    Tendsto (fun κ => root κ k τ) atTop (𝓝 ((k-τ)/(k+1))) := by
  have hk0 := hτ.trans_lt hk
  have h0 : 0 < k+1 := by positivity
  apply tendsto_order.2
  constructor
  · intro b hb
    rw [lt_div_iff₀ h0] at hb
    have he := sub_pos.mpr hb
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      eventually_gt_atTop (2*(1+τ)/(k-τ-b*(k+1)))] with κ hκ h
    have h1 := root_equation hκ hτ hk
    obtain ⟨hr,hu,_⟩ := root_properties hκ hτ hk
    have h2 : root κ k τ < 1 := by rw [lt_div_iff₀ h0] at hu;nlinarith
    rw [div_lt_iff₀ he] at h
    unfold equation at h1
    by_contra! hn
    have h3 := mul_le_mul_of_nonneg_right hn (mul_pos h0 hκ).le
    nlinarith [mul_lt_mul_of_pos_left h2 (add_pos_of_pos_of_nonneg hr hτ)]
  · intro b hb
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with κ hκ
    exact (root_properties hκ hτ hk).2.1.trans hb
end Slope

open Lean in
run_cmd do
  for n in #[``Slope.root_properties, ``Slope.root_mono, ``Slope.root_limit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Right-hand first-order expansions with no differentiability assumptions away from zero. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

open Filter Topology
namespace Slope
abbrev Small := 𝓝[>] (0 : ℝ)
abbrev Near (f : ℝ → ℝ) (a : ℝ) := Tendsto f Small (𝓝 a)

def First (f : ℝ → ℝ) (a b : ℝ) := Near f a ∧ Near (fun e => (f e-a)/e) b

theorem positive : ∀ᶠ e in Small, 0 < e := self_mem_nhdsWithin

theorem vanishes : Near (fun e => e) 0 := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

variable {f u : ℝ → ℝ} {a b c d : ℝ}

theorem First.mk (h : Near (fun e => (f e-a)/e) b) : First f a b := by
  refine ⟨?_,h⟩
  have hh := tendsto_const_nhds (x := a) (f := Small) |>.add (h.mul vanishes)
  rw [mul_zero,add_zero] at hh
  apply hh.congr'
  filter_upwards [positive] with e he
  rw [div_mul_cancel₀ _ he.ne']
  ring

theorem First.const (a : ℝ) : First (fun _ => a) a 0 := by
  exact ⟨tendsto_const_nhds,by simp⟩

theorem First.id : First (fun e => e) 0 1 := by
  apply First.mk
  apply (tendsto_const_nhds (x := (1 : ℝ)) (f := Small)).congr'
  filter_upwards [positive] with e he
  simp [he.ne']

theorem First.add (h : First f a b) (j : First u c d) :
    First (fun e => f e+u e) (a+c) (b+d) := by
  refine ⟨h.1.add j.1,(h.2.add j.2).congr' ?_⟩
  exact Eventually.of_forall fun e => by dsimp;ring

theorem First.sub (h : First f a b) (j : First u c d) :
    First (fun e => f e-u e) (a-c) (b-d) := by
  refine ⟨h.1.sub j.1,(h.2.sub j.2).congr' ?_⟩
  exact Eventually.of_forall fun e => by dsimp;ring

theorem First.mul (h : First f a b) (j : First u c d) :
    First (fun e => f e*u e) (a*c) (b*c+a*d) := by
  refine ⟨h.1.mul j.1,((h.2.mul j.1).add (j.2.const_mul a)).congr' ?_⟩
  exact Eventually.of_forall fun e => by dsimp;ring

theorem First.div (h : First f a b) (j : First u c d) (hc : c ≠ 0) :
    First (fun e => f e/u e) (a/c) ((b*c-a*d)/(c*c)) := by
  have hh := ((h.2.mul_const c).sub (j.2.const_mul a)).div (j.1.mul_const c) (mul_ne_zero hc hc)
  refine ⟨h.1.div j.1 hc,hh.congr' ?_⟩
  filter_upwards [j.1.eventually_ne hc,positive] with e he he'
  dsimp
  field_simp
  ring

theorem First.pow (h : First f 1 b) (k : ℕ) :
    First (fun e => (f e)^k) 1 (k*b) := by
  induction k with
  | zero => simpa using First.const 1
  | succ k ih =>
    convert ih.mul h using 1 <;> simp [pow_succ]
    ring

theorem First.congr (h : First f a b) (he : f =ᶠ[Small] u) : First u a b := by
  refine ⟨h.1.congr' he,h.2.congr' ?_⟩
  filter_upwards [he] with e he'
  simp [he']

theorem first_positive (h : First f a b) (j : First u a d) (hd : d < b) :
    ∀ᶠ e in Small, u e < f e := by
  filter_upwards [positive,j.2.eventually_lt h.2 hd] with e he hu
  linarith [(div_lt_div_iff_of_pos_right he).mp hu]
end Slope

open Lean in
run_cmd do
  for n in #[``Slope.First.div, ``Slope.First.pow, ``Slope.first_positive] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end
