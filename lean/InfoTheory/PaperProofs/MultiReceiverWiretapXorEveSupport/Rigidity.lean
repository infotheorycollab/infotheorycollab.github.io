import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.Bounds
import InfoTheory.Bridge.CoverThomas

/-! Quadratic rigidity, using raw joint masses to include null clouds and outputs. -/
noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve

open Finset

variable {X Z A B : Type*} [Fintype X] [Fintype A] [Fintype B]

def outer (u : X → ℝ) (x y : X) := u x * u y

def QuadraticSpan (w : Z → X → ℝ) : Prop :=
  ∀ M : X → X → ℝ, (∀ i j, M i j = M j i) →
    M ∈ Submodule.span ℝ (Set.range (fun z => outer (w z)))

def mix (u f : X → ℝ) := ∑ x, u x * f x

private theorem extend {w : Z → X → ℝ} (hw : QuadraticSpan w)
    (f g h k : X → ℝ) (he : ∀ z, mix (w z) f * mix (w z) g =
      mix (w z) h * mix (w z) k) (u : X → ℝ) :
    mix u f * mix u g = mix u h * mix u k := by
  let L := fun (M : X → X → ℝ) => ∑ i, ∑ j, M i j * (f j * g i - h j * k i)
  have eval : ∀ v, L (outer v) = mix v f * mix v g - mix v h * mix v k := by
    intro v
    simp only [L, outer, mix, sum_mul, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hz : ∀ M ∈ Submodule.span ℝ (Set.range (fun z => outer (w z))), L M = 0 := by
    intro M hM
    induction hM using Submodule.span_induction with
    | mem M hm =>
      obtain ⟨z,rfl⟩ := hm
      exact (eval _).trans (sub_eq_zero.mpr (he z))
    | zero => simp [L]
    | add m n _ _ hm hn =>
      simp only [L, Pi.add_apply, add_mul, sum_add_distrib] at *
      rw [hm, hn, add_zero]
    | smul r m _ hm =>
      simp only [L, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum] at *
      rw [hm, mul_zero]
  exact sub_eq_zero.mp ((eval _).symm.trans (hz _ (hw (outer u) (fun i j => mul_comm _ _))))

def row (p : A → B → ℝ) (a : A) := ∑ b, p a b
def col (p : A → B → ℝ) (b : B) := ∑ a, p a b
def mass (p : A → B → ℝ) := ∑ a, row p a

def ProductMass (p : A → B → ℝ) : Prop :=
  ∀ a b, p a b * mass p = row p a * col p b

def output (p : X → A → B → ℝ) (u : X → ℝ) (a : A) (b : B) :=
  mix u (fun x => p x a b)

omit [Fintype A] in
theorem row_output (p : X → A → B → ℝ) (u : X → ℝ) (a : A) :
    row (output p u) a = mix u (fun x => row (p x) a) := by
  simp only [row, output, mix, mul_sum]
  rw [sum_comm]

omit [Fintype B] in
theorem col_output (p : X → A → B → ℝ) (u : X → ℝ) (b : B) :
    col (output p u) b = mix u (fun x => col (p x) b) := by
  simp only [col, output, mix, mul_sum]
  rw [sum_comm]

theorem mass_output (p : X → A → B → ℝ) (u : X → ℝ) :
    mass (output p u) = mix u (fun x => mass (p x)) := by
  simp only [mass, row_output, mix, mul_sum]
  rw [sum_comm]

theorem product_all {w : Z → X → ℝ} (hw : QuadraticSpan w)
    (p : X → A → B → ℝ) (he : ∀ z, ProductMass (output p (w z))) (u : X → ℝ) :
    ProductMass (output p u) := by
  simp only [ProductMass, mass_output, row_output, col_output, output] at he ⊢
  exact fun a b => extend hw _ _ _ _ (fun z => he z a b) u

private theorem pair (p q : A → B → ℝ)
    (hp : ProductMass p) (hq : ProductMass q) (hs : ProductMass (p + q))
    (h : mass p ≠ 0) (k : mass q ≠ 0) :
    (fun a => row p a / mass p) = (fun a => row q a / mass q) ∨
    (fun b => col p b / mass p) = (fun b => col q b / mass q) := by
  by_cases ha : ∀ a, row p a / mass p = row q a / mass q
  · exact Or.inl (funext ha)
  push Not at ha
  obtain ⟨a,ha⟩ := ha
  right
  funext b
  apply sub_eq_zero.mp
  refine (mul_eq_zero.mp (show (row p a / mass p - row q a / mass q) *
    (col p b / mass p - col q b / mass q) = 0 from ?_)).resolve_left (sub_ne_zero.mpr ha)
  have e := hs a b
  have e₁ : row (p + q) = row p + row q := by funext i; simp [row, sum_add_distrib]
  have e₂ : col (p + q) = col p + col q := by funext i; simp [col, sum_add_distrib]
  have e₃ : mass (p + q) = mass p + mass q := by simp [mass, e₁, sum_add_distrib]
  rw [e₁, e₂, e₃] at e
  simp only [Pi.add_apply] at e
  field_simp
  linear_combination mass p * mass q * e -
    (mass p + mass q) * mass q * hp a b - (mass p + mass q) * mass p * hq a b

def SingleLayer (p : X → A → B → ℝ) : Prop :=
  (∃ r : A → ℝ, ∀ x a b, p x a b = r a * col (p x) b) ∨
  (∃ c : B → ℝ, ∀ x a b, p x a b = row (p x) a * c b)

private theorem zero_slice (p : A → B → ℝ) (h : ∀ a b, 0 ≤ p a b)
    (hz : mass p = 0) : p = 0 := by
  funext a b
  apply le_antisymm _ (h a b)
  change p a b ≤ 0
  rw [← hz]
  exact le_trans (single_le_sum (f := p a) (fun i _ => h a i) (mem_univ b))
    (single_le_sum (f := row p) (fun i _ => sum_nonneg fun j _ => h i j) (mem_univ a))

theorem rigidity {w : Z → X → ℝ} (hw : QuadraticSpan w)
    (p : X → A → B → ℝ) (hn : ∀ x a b, 0 ≤ p x a b)
    (he : ∀ z, ProductMass (output p (w z))) : SingleLayer p := by
  classical
  let e (x i : X) : ℝ := if i = x then 1 else 0
  have each (x : X) : ProductMass (p x) := by
    have h : output p (e x) = p x := by funext a b; simp [output, mix, e]
    rw [← h]
    exact product_all hw p he _
  have both (x y : X) : ProductMass (p x + p y) := by
    have h : output p (e x + e y) = p x + p y := by
      funext a b
      simp [output, mix, add_mul, sum_add_distrib, e]
    rw [← h]
    exact product_all hw p he _
  let S := {x : X // mass (p x) ≠ 0}
  let r (x : S) (a : A) := row (p x) a / mass (p x)
  let c (x : S) (b : B) := col (p x) b / mass (p x)
  have hp (x y : S) : r x = r y ∨ c x = c y :=
    pair _ _ (each x) (each y) (both x y) x.property y.property
  by_cases hs : Nonempty S
  · obtain ⟨i⟩ := hs
    by_cases hr : ∀ j, r i = r j
    · refine Or.inl ⟨r i, ?_⟩
      intro x a b
      by_cases hx : mass (p x) = 0
      · simp [zero_slice _ (hn x) hx, col]
      rw [hr ⟨x,hx⟩]
      change _ = row (p x) a / mass (p x) * _
      rw [div_mul_eq_mul_div, ← each x a b, mul_div_cancel_right₀ _ hx]
    push Not at hr
    obtain ⟨j,hj⟩ := hr
    have hc (k : S) : c i = c k := by
      rcases hp i k with h|h
      · exact ((hp i j).resolve_left hj).trans ((hp j k).resolve_left
          (fun h' => hj (h.trans h'.symm)))
      exact h
    refine Or.inr ⟨c i, ?_⟩
    intro x a b
    by_cases hx : mass (p x) = 0
    · simp [zero_slice _ (hn x) hx, row]
    rw [hc ⟨x,hx⟩]
    change _ = _ * (col (p x) b / mass (p x))
    rw [← mul_div_assoc, ← each x a b, mul_div_cancel_right₀ _ hx]
  refine Or.inl ⟨0, ?_⟩
  intro x a b
  have hz : mass (p x) = 0 := by by_contra h; exact hs ⟨⟨x,h⟩⟩
  simp [zero_slice _ (hn x) hz]

theorem product_of_single (p : X → A → B → ℝ) (h : SingleLayer p) (u : X → ℝ) :
    ProductMass (output p u) := by
  rcases h with ⟨r,hr⟩|⟨c,hc⟩
  · have he (a : A) (b : B) : output p u a b = r a * col (output p u) b := by
      rw [col_output]
      simp only [output, mix, hr, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    have hm : mass (output p u) = ∑ b, col (output p u) b := sum_comm
    intro a b
    rw [he, hm]
    have hrow : row (output p u) a = r a * ∑ b, col (output p u) b := by
      rw [row, mul_sum]
      exact sum_congr rfl fun b _ => he a b
    rw [hrow]
    ring
  · have he (a : A) (b : B) : output p u a b = row (output p u) a * c b := by
      rw [row_output]
      simp only [output, mix, hc, sum_mul]
      exact sum_congr rfl fun i _ => by ring
    intro a b
    have hcol : col (output p u) b = mass (output p u) * c b := by
      rw [col, mass, sum_mul]
      exact sum_congr rfl fun a _ => he a b
    rw [he, hcol]
    ring

open InfoTheory.Bridge
variable {C : Type*} [Fintype C]

def slice (P : ProbDist (A × B × C)) (c : C) (a : A) (b : B) := P.pmf (a,b,c)

theorem zero_iff_product (P : ProbDist (A × B × C)) :
    condMutualInfo P = 0 ↔ ∀ c, ProductMass (slice P c) := by
  classical
  have h₁ (a : A) (c : C) : (P.map fun t => (t.1,t.2.2)).pmf (a,c) = row (slice P c) a := by
    simp [ProbDist.map, Fintype.sum_prod_type, row, slice, ite_and]
  have h₂ (b : B) (c : C) : (P.map fun t => (t.2.1,t.2.2)).pmf (b,c) = col (slice P c) b := by
    simp [ProbDist.map, Fintype.sum_prod_type, col, slice]
  have h₃ (c : C) : (P.map fun t => t.2.2).pmf c = mass (slice P c) := by
    simp [ProbDist.map, Fintype.sum_prod_type, mass, row, slice]
  have eq (a : A) (b : B) (c : C) :
      (condIndepDist P).pmf (a,b,c) = row (slice P c) a * col (slice P c) b / mass (slice P c) := by
    simp only [condIndepDist, h₁, h₂, h₃]
    split
    · rename_i h
      simp [h]
    rfl
  have null (c : C) (h : mass (slice P c) = 0) : slice P c = 0 :=
    zero_slice _ (fun _ _ => P.nonneg _) h
  rw [condMutualInfo_eq_zero_iff]
  constructor
  · intro h c a b
    by_cases hc : mass (slice P c) = 0
    · simp [null c hc, row, col]
    exact (eq_div_iff hc).mp ((congrArg (fun R : ProbDist (A × B × C) => R.pmf (a,b,c)) h).trans
      (eq a b c))
  intro h
  have ext : ∀ R S : ProbDist (A × B × C), (∀ t, R.pmf t = S.pmf t) → R = S := by
    rintro ⟨r,_,_⟩ ⟨s,_,_⟩ e
    cases (show r = s from funext e)
    rfl
  apply ext
  rintro ⟨a,b,c⟩
  rw [eq]
  change slice P c a b = _
  by_cases hc : mass (slice P c) = 0
  · rw [hc, div_zero, null c hc]; rfl
  exact (eq_div_iff hc).mpr (h c a b)


section Scores
variable {I O Y₁ Y₂ : Type} [Fintype I] [Fintype O] [Fintype Y₁] [Fintype Y₂]

def cloud (p : Aux I) (q : p.Q) (u : p.U) (x : I) (a : p.A) (b : p.B) :=
  p.law.pmf (q,u,a,b,x)

def FeasibleOne (p : Aux I) := ∀ q u, SingleLayer (cloud p q u)

def columns (E : DMC I O) (z : O) (x : I) := E.trans x z

theorem slice_private (E : DMC I O) (p : Aux I) (q : p.Q) (u : p.U) (z : O) :
    slice (privateLaw E p) (q,u,z) = output (cloud p q u) (columns E z) := by
  classical
  funext a b
  simp [slice, privateLaw, Aux.joint, DMC.joint, ProbDist.map, Fintype.sum_prod_type,
    output, cloud, mix, columns, ite_and, mul_comm]

theorem feasible_zero (E : DMC I O) (p : Aux I) (h : FeasibleOne p) : penalty E p = 0 := by
  apply (zero_iff_product _).mpr
  rintro ⟨q,u,z⟩
  rw [slice_private]
  exact product_of_single _ (h q u) _

theorem quadratic_rigidity (E : DMC I O) (hw : QuadraticSpan (columns E)) (p : Aux I) :
    penalty E p = 0 ↔ FeasibleOne p := by
  refine ⟨fun h q u => rigidity hw _ (fun _ _ _ => p.law.nonneg _) ?_, feasible_zero E p⟩
  intro z
  rw [← slice_private]
  exact (zero_iff_product _).mp h _

def CEGOne (W₁ : DMC I Y₁) (W₂ : DMC I Y₂) (E : DMC I O) :=
  sSup {r : ℝ | ∃ p : Aux I, FeasibleOne p ∧ CEGScore W₁ W₂ E p = r}

theorem ceg_collapse (W₁ : DMC I Y₁) (W₂ : DMC I Y₂) (E : DMC I O)
    (hw : QuadraticSpan (columns E)) : CEG W₁ W₂ E = CEGOne W₁ W₂ E := by
  simp only [CEG, CEGOne, quadratic_rigidity E hw]

end Scores

run_cmd do
  for result in #[``score_le_YAG, ``rigidity, ``zero_iff_product, ``feasible_zero,
      ``quadratic_rigidity, ``ceg_collapse] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve
