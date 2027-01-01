module
public import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Criterion

@[expose] public section
namespace InfoTheory.PaperProofs.HigherGenusMdsAgLengths
open Finset Module
open scoped Classical ComplexConjugate
noncomputable section
variable {J F V : Type*} [AddCommGroup J] [Fintype J] [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {g n k : ℕ} {r : ℝ}

/-- Coordinates of pointed curves. The classes in higher degrees are norms
of the Abel images taken with the original base point. -/
structure PointedCurve (J : Type*) [AddCommGroup J] [Fintype J] (n g : ℕ) (r : ℝ) where
  size : ℕ → ℕ
  N : (m : ℕ) → Fin (size m) → J
  index : Fin n ↪ Fin (size 0)
  start : Fin n
  origin : N 0 (index start) = 0
  positive : 0 ≤ r
  hw : ∀ m, |(size m:ℝ)-((r^(m+1))^2 + 1)| ≤ 2*g*r^(m+1)
  jac : (Fintype.card J:ℝ) ≤ (r+1)^(2*g)
  angles : Fin n → AddChar J ℂ → Fin (2*g-2) → ℝ
  artin : ∀ p χ, χ ≠ 1 → ∀ m,
    ∑ P, χ (N m P - (m+1) • N 0 (index p)) =
      -(r:ℂ)^(m+1) * ∑ i, Complex.exp (angles p χ i * Complex.I)^(m+1)

namespace PointedCurve
variable (X : PointedCurve J n g r)
def x (i : Fin n) := X.N 0 (X.index i)
def ev (p : Fin n) (m : ℕ) := dualAt ∘ (fun P => X.N m P - (m+1) • X.x p)

lemma ev_zero (p : Fin n) :
    X.ev p 0 = dualAt ∘ (fun P => X.N 0 P - X.x p) := by simp [ev]

lemma ev_start : X.ev X.start 0 = dualAt ∘ X.N 0 := by
  simp [ev_zero,x,X.origin,Function.comp_def]

def toTraceData : TraceData (dualAt ∘ X.x) r g where
  size := X.size
  points := X.index
  eval := X.ev
  base p i χ := by
    rw [X.ev_zero]
    change χ (X.x i-X.x p) = χ (X.x i) * conj (χ (X.x p))
    rw [χ.map_sub_eq_div,div_eq_mul_inv,Complex.inv_eq_conj (χ.norm_apply _)]
  angle := X.angles
  weil m := by linarith [(abs_le.mp (X.hw m)).2]
  artin p χ hχ m := by
    have he : charSum (X.ev p m) χ = _ := X.artin p χ hχ m
    rw [he,← Complex.ofReal_pow,← Complex.ofReal_neg,Complex.re_ofReal_mul,Complex.re_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [← Complex.exp_nat_mul, ← mul_assoc,← Complex.exp_ofReal_mul_I_re]
    push_cast
    rfl

lemma bound (hg : 2 ≤ g) (χ : AddChar J ℂ) (hχ : χ ≠ 1) :
    ‖charSum (X.ev X.start 0) χ‖ ≤ weilFactor g * r := by
  have he : charSum (X.ev X.start 0) χ = _ := X.artin X.start χ hχ 0
  rw [he,norm_mul,norm_neg,pow_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg X.positive]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) X.positive).trans_eq ?_
  simp [weilFactor,Complex.norm_exp_ofReal_mul_I,Nat.cast_sub (show 2 ≤ 2*g by omega)]
  ring

variable {rat θ : Set J} {b : J}
def toCodeData (D : DivisorSpaces F V X.x rat θ g k)
    (hg : 2 ≤ g) (hk : 1 ≤ k) (hn : k+g-1 < n) (hb : b ∈ rat)
    (h : MeetsSingleton ((D.codes hk hn).space b) k)
    (eff : ∀ f : Fin (g-1) → Fin (X.size 0), ∑ i, X.N 0 (f i) ∈ θ) :
    CodeData (dualAt ∘ X.x) r g k where
  toTraceData := X.toTraceData
  start := X.start
  original i := by
    change X.ev X.start 0 (X.index i) = _
    rw [X.ev_start]; rfl
  target := dualAt b
  avoid := by
    change Avoids _ (X.ev X.start 0) _ _ _
    rw [X.ev_start]
    exact avoids_dual (D.residual hk hn hb) h _ eff
  dimension := hk
  codimension := by rw [Fintype.card_fin]; omega
  lower := by
    change _ ≤ (X.size 0:ℝ)
    have hw := (abs_le.mp (X.hw 0)).1
    simp at hw
    linarith
  jacobian := by rw [AddChar.card_eq]; exact X.jac
  character := X.bound hg

variable (Y : PointedCurve J n 3 r)

/-- A degree-two effective divisor occurs twice in the disjoint union of
ordered pairs and quadratic points. A diagonal occurs once on each side,
a split pair in its two orders, and a closed point in its two embeddings. -/
structure Pairs where
  count : ℕ
  cls : Fin count → J
  twice : ((Fin (Y.size 0) × Fin (Y.size 0)) ⊕ Fin (Y.size 1)) ≃ Bool × Fin count
  compat : ∀ u, Sum.elim (fun a => Y.N 0 a.1 + Y.N 0 a.2) (Y.N 1) u = cls (twice u).2

namespace Pairs
variable {Y} (A : Pairs Y)
def move (p : Fin n) (v : Fin A.count) := A.cls v - 2 • Y.x p

lemma count_eq : 2*A.count = Y.size 0 ^ 2 + Y.size 1 := by
  simpa [sq] using (Fintype.card_congr A.twice).symm

lemma split (p : Fin n) (χ : AddChar J ℂ) :
    2*charSum (dualAt ∘ A.move p) χ =
      (charSum (Y.ev p 0) χ)^2 + charSum (Y.ev p 1) χ := by
  let f (u : Bool × Fin A.count) := χ (A.move p u.2)
  have hh := Equiv.sum_comp A.twice f
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type] at hh
  simp only [f,move,← A.compat,Sum.elim_inl,Sum.elim_inr] at hh
  have hx (a b : J) : χ (a+b-2 • Y.x p) = χ (a-Y.x p) * χ (b-Y.x p) := by
    rw [← χ.map_add_eq_mul,two_smul]
    congr 1
    abel
  simp_rw [hx,← mul_sum,← sum_mul] at hh
  rw [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat] at hh
  rw [Y.ev_zero,sq]
  exact hh.symm

lemma roots (p : Fin n) (χ : AddChar J ℂ) (hχ : χ ≠ 1) :
    ∃ u : Fin 4 → ℂ, (∀ i, ‖u i‖ = 1) ∧
      charSum (Y.ev p 0) χ = r * ∑ i, u i ∧
      charSum (dualAt ∘ A.move p) χ = (r:ℂ)^2 * ((∑ i, u i)^2 - ∑ i, u i^2)/2 := by
  let u : Fin 4 → ℂ := fun i => Complex.exp (Y.angles p χ i * Complex.I)
  have he : charSum (Y.ev p 0) χ = -(r:ℂ) * ∑ i, u i := by
    have h : charSum (Y.ev p 0) χ = _ := Y.artin p χ hχ 0
    simpa [u] using h
  have h2 : charSum (Y.ev p 1) χ = -(r:ℂ)^2 * ∑ i, u i ^ 2 := Y.artin p χ hχ 1
  refine ⟨fun i => -u i,fun i => by simp [u,Complex.norm_exp_ofReal_mul_I],?_,?_⟩
  · rw [he,sum_neg_distrib]; ring
  simp_rw [neg_sq,sum_neg_distrib]
  have hs := A.split p χ
  rw [he,h2] at hs
  linear_combination hs / 2

lemma pair_mem (hA : ∀ v, A.cls v ∈ θ) (u v : Fin (Y.size 0)) :
    Y.N 0 u + Y.N 0 v ∈ θ := by
  have he := A.compat (.inl (u,v))
  change Y.N 0 u + Y.N 0 v = _ at he
  rw [he]
  exact hA _

def toGenusThree (D : DivisorSpaces F V Y.x rat θ 3 k)
    (hk : 1 ≤ k) (hn : k+3-1 < n) (hb : b ∈ rat)
    (h : MeetsSingleton ((D.codes hk hn).space b) k)
    (hA : ∀ v, A.cls v ∈ θ) : GenusThree (dualAt ∘ Y.x) r k := by
  have heff (f : Fin (3-1) → Fin (Y.size 0)) : ∑ i, Y.N 0 (f i) ∈ θ := by
    rw [Fin.sum_univ_two]
    exact A.pair_mem hA _ _
  have hh (p : Fin n) := avoids_three (rebase (D.residual hk hn hb) (Y.x p) 2) h
    (fun a => Y.N 0 a-Y.x p) (A.move p) (Y.index p) (sub_self _)
    (by
      intro u v
      change Y.N 0 u-Y.x p+(Y.N 0 v-Y.x p)+2 • Y.x p ∈ θ
      rw [two_smul]
      convert A.pair_mem hA u v using 1
      abel)
    (by intro v; simpa [move] using hA v)
  refine {
    toCodeData := Y.toCodeData D (by decide) hk hn hb h heff
    count := A.count
    count_eq := A.count_eq
    lower₂ := ?_
    effective := fun p => dualAt ∘ A.move p
    shift := fun p => dualAt (b-(k+2) • Y.x p)
    zero := ?_
    one := ?_
    two := ?_
    ordered := ?_
    roots := A.roots }
  · change _ ≤ (Y.size 1 : ℝ)
    have hw := (abs_le.mp (Y.hw 1)).1
    norm_num at hw
    linarith
  all_goals
    intro p
    simp only [toCodeData,toTraceData,ev_zero]
  · exact (hh p).1
  · exact (hh p).2.1
  · exact (hh p).2.2.1
  · exact (hh p).2.2.2
end Pairs
end PointedCurve
end
end InfoTheory.PaperProofs.HigherGenusMdsAgLengths
