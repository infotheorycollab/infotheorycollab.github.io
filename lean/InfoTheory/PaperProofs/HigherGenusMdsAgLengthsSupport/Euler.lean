module
public import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Realize
public import Mathlib.RingTheory.PowerSeries.Derivative

@[expose] public section
namespace InfoTheory.PaperProofs.HigherGenusMdsAgLengths.Euler
open PowerSeries Finset
open scoped Classical
noncomputable section
variable {ι β J : Type*} [AddCommGroup J] {n g m : ℕ} {r : ℝ}

def factor (d : ℕ) (a : ℂ) : PowerSeries ℂ := 1 - C a * X^d

def mass (d : ℕ) (a : ℂ) (k : ℕ) : ℂ :=
  if d ∣ k then (d:ℂ) * a^(k/d) else 0

def series (d : ℕ) (a : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k => if k = 0 then 0 else mass d a k

lemma one_factor (d : ℕ) (hd : 0 < d) (a : ℂ) :
    factor d a * series d a = -(derivative (factor d a) * X) := by
  rw [factor,map_sub,derivative_one,derivative_C_mul_X_pow,zero_sub,neg_mul,neg_neg,
    mul_assoc,← pow_succ,Nat.sub_add_cancel hd,sub_mul,one_mul,mul_assoc]
  ext k
  rw [map_sub,coeff_C_mul,coeff_X_pow_mul',coeff_C_mul_X_pow,series,coeff_mk,coeff_mk]
  rcases lt_trichotomy k d with h|rfl|h
  · have hn : k = 0 ∨ ¬ d ∣ k := by
      by_cases hk : k = 0
      · exact .inl hk
      exact .inr fun he => h.not_ge (Nat.le_of_dvd (by omega) he)
    rcases hn with h0|hn
    · simp [h0,hd.ne',hd.ne]
    simp [mass,hn,h.not_ge,h.ne]
  · simp [mass,hd.ne',Nat.div_self hd,mul_comm]
  have hp : k-d ≠ 0 := by omega
  have he : d ∣ k-d ↔ d ∣ k := by
    constructor
    · intro he
      simpa [Nat.sub_add_cancel h.le] using dvd_add he (dvd_refl d)
    exact fun he => Nat.dvd_sub he (dvd_refl d)
  simp only [ite_eq_left h.le,ite_eq_right hp,ite_eq_right h.ne',ite_eq_right
    (show k ≠ 0 by omega),mass,he]
  split
  · have hh : k/d = (k-d)/d + 1 := by
      conv => lhs; rw [← Nat.sub_add_cancel h.le,Nat.add_div_right _ hd]
    rw [hh,pow_succ]
    ring
  ring

lemma multiply {P Q A B : PowerSeries ℂ}
    (h : P*A = -(derivative P * X)) (h' : Q*B = -(derivative Q * X)) :
    (P*Q)*(A+B) = -(derivative (P*Q) * X) := by
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  linear_combination Q*h + P*h'

lemma product (d : ι → ℕ) (hd : ∀ i, 0 < d i) (a : ι → ℂ) (s : Finset ι) :
    (∏ i ∈ s, factor (d i) (a i))*(∑ i ∈ s, series (d i) (a i)) =
      -(derivative (∏ i ∈ s, factor (d i) (a i))*X) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact multiply (one_factor _ (hd i) _) ih

lemma extract {P A : PowerSeries ℂ} (h : P*A = -(derivative P * X))
    (trunc : ∀ j ≤ m+1, PowerSeries.coeff j P = PowerSeries.coeff j (1 : PowerSeries ℂ)) :
    PowerSeries.coeff (m+1) A = 0 := by
  have he : PowerSeries.coeff (m+1) (P*A) = PowerSeries.coeff (m+1) (1*A) := by
    rw [coeff_mul,coeff_mul]
    apply sum_congr rfl
    intro p hp
    rw [trunc _ (by have := mem_antidiagonal.mp hp; omega)]
  rw [one_mul,h,map_neg,coeff_succ_mul_X,coeff_derivative,trunc _ le_rfl] at he
  simpa [coeff_one] using he.symm

variable [Fintype ι] [Fintype β]

/-- At each precision m+1, the finite list indexes all closed points up
to that degree. Multiplying the reciprocal Euler factors by the polynomial
of Frobenius roots gives one through this precision. -/
lemma power_sum (d : ι → ℕ) (hd : ∀ i, 0 < d i) (a : ι → ℂ) (z : β → ℂ)
    (trunc : ∀ j ≤ m+1, PowerSeries.coeff j
      ((∏ i, factor (d i) (a i))*(∏ i, factor 1 (z i))) = PowerSeries.coeff j (1 : PowerSeries ℂ)) :
    ∑ i, mass (d i) (a i) (m+1) = - ∑ i, z i^(m+1) := by
  have h := extract (multiply (product d hd a univ) (product (fun _ => 1) (by simp) z univ)) trunc
  rw [map_add,map_sum,map_sum] at h
  apply eq_neg_of_add_eq_zero_left
  simpa [series,mass] using h

structure Orbits (J : Type*) [AddCommGroup J] (n m : ℕ) (N : Fin n → J) where
  count : ℕ
  d : Fin count → ℕ
  pos : ∀ i, 0 < d i
  cls : Fin count → J
  pts : (Σ i, Fin (if d i ∣ m+1 then d i else 0)) ≃ Fin n
  norm : ∀ i j, N (pts ⟨i,j⟩) = ((m+1)/d i) • cls i

variable {N : Fin n → J} (O : Orbits J n m N)

def atBase (p : J) (i : Fin O.count) := O.cls i - O.d i • p

lemma orbit_sum (p : J) (χ : AddChar J ℂ) :
    ∑ P, χ (N P - (m+1) • p) =
      ∑ i, mass (O.d i) (χ (atBase O p i)) (m+1) := by
  rw [← Equiv.sum_comp O.pts (fun P => χ (N P - (m+1) • p)),Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  simp_rw [O.norm]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  by_cases h : O.d i ∣ m+1
  · have he : ((m+1)/O.d i) • atBase O p i =
        ((m+1)/O.d i) • O.cls i - (m+1) • p := by
      rw [atBase,smul_sub,smul_smul,Nat.div_mul_cancel h]
    rw [← he,χ.map_nsmul_eq_pow,mass,ite_eq_left h,ite_eq_left h]
  simp [h,mass]

lemma artin (p : J) (χ : AddChar J ℂ) (θ : Fin (2*g-2) → ℝ)
    (trunc : ∀ j ≤ m+1, PowerSeries.coeff j
      ((∏ i, factor (O.d i) (χ (atBase O p i)))*
       (∏ i, factor 1 ((r:ℂ)*Complex.exp (θ i * Complex.I)))) = PowerSeries.coeff j (1 : PowerSeries ℂ)) :
    ∑ P, χ (N P - (m+1) • p) =
      -(r:ℂ)^(m+1) * ∑ i, Complex.exp (θ i * Complex.I)^(m+1) := by
  rw [orbit_sum O p χ,power_sum O.d O.pos _ _ trunc]
  simp_rw [mul_pow,← mul_sum,neg_mul]
/-- Turn the unramified Euler product into a single family of simultaneous
trace identities. The root list is quantified before the extension degree. -/
def ofEuler [Fintype J] (size : ℕ → ℕ) (N : (m : ℕ) → Fin (size m) → J)
    (index : Fin n ↪ Fin (size 0)) (start : Fin n) (origin : N 0 (index start) = 0)
    (positive : 0 ≤ r)
    (hw : ∀ m, |(size m:ℝ)-((r^(m+1))^2 + 1)| ≤ 2*g*r^(m+1))
    (jac : (Fintype.card J:ℝ) ≤ (r+1)^(2*g))
    (orbits : ∀ m, Orbits J (size m) m (N m))
    (angles : Fin n → AddChar J ℂ → Fin (2*g-2) → ℝ)
    (polynomial : ∀ p (χ : AddChar J ℂ), χ ≠ 1 → ∀ m, ∀ j ≤ m+1, PowerSeries.coeff j
      ((∏ i, factor ((orbits m).d i) (χ (atBase (orbits m) (N 0 (index p)) i)))*
       (∏ i, factor 1 ((r:ℂ)*Complex.exp (angles p χ i * Complex.I)))) =
        PowerSeries.coeff j (1 : PowerSeries ℂ)) : PointedCurve J n g r where
  size := size
  N := N
  index := index
  start := start
  origin := origin
  positive := positive
  hw := hw
  jac := jac
  angles := angles
  artin p χ hχ m := artin (g := g) (orbits m) _ χ (angles p χ) (polynomial p χ hχ m)

section Two
variable {U Q : Type*} [LinearOrder U]
abbrev Sorted (U : Type*) [LinearOrder U] := {p : U × U // p.1 ≤ p.2}

def sortPair : (U × U ⊕ U) ≃ Bool × Sorted U where
  toFun
    | .inl (a,b) => if h : a ≤ b then (false,⟨(a,b),h⟩)
                    else (true,⟨(b,a),(lt_of_not_ge h).le⟩)
    | .inr a => (true,⟨(a,a),le_rfl⟩)
  invFun
    | (false,p) => .inl p.val
    | (true,⟨(a,b),_⟩) => if a = b then .inr a else .inl (b,a)
  left_inv := by
    rintro (⟨a,b⟩|a)
    · by_cases h : a ≤ b
      · simp [h]
      simp [h,(lt_of_not_ge h).ne]
    simp
  right_inv := by
    rintro ⟨(_|_),⟨⟨a,b⟩,h⟩⟩
    · simp [h]
    change a ≤ b at h
    rcases h.eq_or_lt with rfl|h
    · simp
    simp [h.ne,h.not_ge]

lemma sort_class (j : U → J) (a b : U) :
    j (sortPair (.inl (a,b))).2.val.1 + j (sortPair (.inl (a,b))).2.val.2 =
      j a + j b := by
  by_cases h : a ≤ b <;> simp [sortPair,h,add_comm]

def splitTwo (e : β ≃ (U ⊕ Bool × Q)) :
    ((U × U) ⊕ β) ≃ Bool × (Sorted U ⊕ Q) :=
  (Equiv.sumCongr (Equiv.refl _) e).trans <|
    (Equiv.sumAssoc _ _ _).symm.trans <|
      (Equiv.sumCongr sortPair (Equiv.refl _)).trans (Equiv.prodSumDistrib _ _ _).symm

omit [Fintype β] in
lemma split_class (e : β ≃ (U ⊕ Bool × Q)) (j : U → J) (z : β → J) (q : Q → J)
    (hn : ∀ v, z v = Sum.elim (fun a => j a+j a) (fun t => q t.2) (e v))
    (t : (U × U) ⊕ β) :
    Sum.elim (fun p => j p.1+j p.2) z t =
      Sum.elim (fun p : Sorted U => j p.val.1 + j p.val.2) q (splitTwo e t).2 := by
  rcases t with ⟨a,b⟩|v
  · exact (sort_class j a b).symm
  rw [Sum.elim_inr,hn v]
  cases he : e v with
  | inl a => simp [splitTwo,he,sortPair]
  | inr a => simp [splitTwo,he]

variable [Fintype J] [Fintype Q]

/-- Over the quadratic extension, each rational point contributes once,
and every degree-two orbit contributes its two conjugates. The resulting
double count treats diagonal pairs without a division by two. -/
def pairs (Y : PointedCurve J n 3 r)
    (e : Fin (Y.size 1) ≃ (Fin (Y.size 0) ⊕ Bool × Q)) (q : Q → J)
    (hn : ∀ v, Y.N 1 v =
      Sum.elim (fun a => Y.N 0 a+Y.N 0 a) (fun t => q t.2) (e v)) :
    PointedCurve.Pairs Y where
  count := Fintype.card (Sorted (Fin (Y.size 0)) ⊕ Q)
  cls := (Sum.elim (fun p : Sorted (Fin (Y.size 0)) =>
    Y.N 0 p.val.1 + Y.N 0 p.val.2) q) ∘ (Fintype.equivFin _).symm
  twice := (splitTwo e).trans (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin _))
  compat t := by
    rw [split_class e _ _ q hn t]
    simp
end Two

end
end InfoTheory.PaperProofs.HigherGenusMdsAgLengths.Euler
