import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.Bounds

/-! The Löwner criterion of Makur and Polyanskiy, Proposition 8 (arXiv:1609.06877),
converted into one universal rational polynomial test on the open simplex.
An unreachable column contributes zero, and is omitted from the denominator. -/
noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Decision
open Finset MvPolynomial
variable {I Y Z : Type} [Fintype I] [Fintype Y] [Fintype Z]

abbrev Poly (I : Type) := MvPolynomial (I ⊕ I) ℚ

variable (W : I → Y → ℚ)

def project (p : I → ℝ) (y : Y) : ℝ := ∑ i, p i * (W i y : ℝ)
def lin (f : I → I ⊕ I) (y : Y) : Poly I := ∑ i, X (f i) * C (W i y)
def live : Finset Y := univ.filter fun y => ∃ i, 0 < W i y
def denom : Poly I := ∏ y ∈ live W, lin W Sum.inl y
def numer [DecidableEq Y] : Poly I :=
  ∑ y ∈ live W, lin W Sum.inr y ^ 2 * ∏ z ∈ (live W).erase y, lin W Sum.inl z

def form (p v : I → ℝ) := ∑ y, project W v y ^ 2 / project W p y

variable {W}

theorem live_pos (hn : ∀ i y, 0 ≤ W i y) {p : I → ℝ} (hp : ∀ i, 0 < p i)
    {y : Y} (hy : y ∈ live W) : 0 < project W p y := by
  obtain ⟨i,hi⟩ := (mem_filter.mp hy).2
  exact sum_pos' (fun j _ => mul_nonneg (hp j).le (by exact_mod_cast hn j y))
    ⟨i, mem_univ _, mul_pos (hp i) (by exact_mod_cast hi)⟩

theorem dead_zero (hn : ∀ i y, 0 ≤ W i y) {y : Y} (h : y ∉ live W) (v : I → ℝ) :
    project W v y = 0 := by
  apply sum_eq_zero
  intro i _
  have hz : W i y = 0 := le_antisymm (not_lt.mp fun g => h (mem_filter.mpr
    ⟨mem_univ _,i,g⟩)) (hn i y)
  simp [hz]

theorem eval_denom (W : I → Y → ℚ) (p v : I → ℝ) :
    aeval (Sum.elim p v) (denom W) = ∏ y ∈ live W, project W p y := by
  simp [denom,lin,project]

theorem denom_pos (hn : ∀ i y, 0 ≤ W i y) {p : I → ℝ} (hp : ∀ i, 0 < p i) (v : I → ℝ) :
    0 < aeval (Sum.elim p v) (denom W) := by
  rw [eval_denom]
  exact prod_pos fun _ hy => live_pos hn hp hy

theorem eval_numer [DecidableEq Y] (hn : ∀ i y, 0 ≤ W i y) {p : I → ℝ}
    (hp : ∀ i, 0 < p i) (v : I → ℝ) :
    aeval (Sum.elim p v) (numer W) = form W p v * aeval (Sum.elim p v) (denom W) := by
  have e : form W p v = ∑ y ∈ live W, project W v y ^ 2 / project W p y := by
    symm
    exact sum_subset (subset_univ _) fun y _ hy => by rw [dead_zero hn hy p, div_zero]
  rw [e,sum_mul,eval_denom,numer,map_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [← mul_prod_erase _ (fun z => project W p z) hy, ← mul_assoc,
    div_mul_cancel₀ _ (live_pos hn hp hy).ne']
  simp [lin,project]

variable [DecidableEq Z] [DecidableEq Y]

def test (E : I → Z → ℚ) (B : I → Y → ℚ) :=
  numer E * denom B - numer B * denom E

theorem test_iff {E : I → Z → ℚ} (he : ∀ i z, 0 ≤ E i z) (hn : ∀ i y, 0 ≤ W i y)
    {p : I → ℝ} (hp : ∀ i, 0 < p i) (v : I → ℝ) :
    0 ≤ aeval (Sum.elim p v) (test E W) ↔ form W p v ≤ form E p v := by
  rw [test,map_sub,map_mul,map_mul,eval_numer he hp,eval_numer hn hp,
    sub_nonneg,mul_assoc,mul_assoc, mul_comm (aeval _ (denom W))]
  exact mul_le_mul_iff_left₀ (mul_pos (denom_pos he hp v) (denom_pos hn hp v))

omit [DecidableEq Y] in
theorem project_sum (h : ∀ i, ∑ y, W i y = 1) (v : I → ℝ) :
    ∑ y, project W v y = ∑ i, v i := by
  unfold project
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [← mul_sum, ← Rat.cast_sum, h, Rat.cast_one, mul_one]

omit [DecidableEq Y] in
theorem shift (hn : ∀ i y, 0 ≤ W i y) (hs : ∀ i, ∑ y, W i y = 1)
    {p : I → ℝ} (hp : ∀ i, 0 < p i) (v : I → ℝ) (c : ℝ) :
    form W p (fun i => v i - c * p i) =
      form W p v - 2*c*(∑ i, v i) + c^2*(∑ i, p i) := by
  rw [← project_sum hs v, ← project_sum hs p]
  simp only [form, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  have h : project W (fun i => v i - c * p i) y = project W v y - c * project W p y := by
    simp [project, sub_mul, sum_sub_distrib,mul_assoc,mul_sum]
  rw [h]
  by_cases hy : y ∈ live W
  · have g := live_pos hn hp hy
    field_simp
    ring
  simp [dead_zero hn hy v, dead_zero hn hy p]

/-- The scalar quadratic-form version of the Löwner test. -/
def Loewner (E : I → Z → ℚ) (B : I → Y → ℚ) :=
  ∀ p : I → ℝ, (∀ i, 0 < p i) → ∑ i, p i = 1 → ∀ v : I → ℝ, form B p v ≤ form E p v

def Sentence (P : Poly I) :=
  ∀ p v : I → ℝ, (∀ i, 0 < p i) → ∑ i, p i = 1 → ∑ i, v i = 0 →
    0 ≤ aeval (Sum.elim p v) P

theorem polynomial_criterion {E : I → Z → ℚ} (he : ∀ i z, 0 ≤ E i z)
    (hes : ∀ i, ∑ z, E i z = 1) (hn : ∀ i y, 0 ≤ W i y) (hs : ∀ i, ∑ y, W i y = 1) :
    Loewner E W ↔ Sentence (test E W) := by
  constructor
  · exact fun h p v hp hp' _ => (test_iff he hn hp v).mpr (h p hp hp' v)
  intro h p hp hp' v
  let c := ∑ i, v i
  have hz : ∑ i, (v i - c * p i) = 0 := by
    rw [sum_sub_distrib, ← mul_sum, hp', mul_one, sub_self]
  have g := (test_iff he hn hp _).mp (h p _ hp hp' hz)
  rw [shift he hes hp, shift hn hs hp] at g
  linarith

run_cmd do
  let axioms ← Lean.collectAxioms ``polynomial_criterion
  for ax in axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Decision
