module
public import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Families
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section
namespace InfoTheory.PaperProofs.HigherGenusMdsAgLengths.Binary
open Finset Module Real Families Polynomial
open scoped Classical
noncomputable section
variable {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
  {m g s : ℕ}

lemma roots (_hm : 0 < m) (hd : m ∣ Fintype.card E - 1) :
    (nthRootsFinset m (1:E)).card = m := by
  obtain ⟨a,ha⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic Eˣ)
  rw [Nat.card_eq_fintype_card,Fintype.card_units] at ha
  have h := IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr ha)
  obtain ⟨d,hd⟩ := hd
  have he : 1 < Fintype.card E := Fintype.one_lt_card
  have hp : d ≠ 0 := by intro hz; rw [hz,mul_zero] at hd; omega
  rw [hd] at h
  have hu := h.pow_of_dvd hp (dvd_mul_left d m)
  rw [Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hp)] at hu
  exact hu.card_nthRootsFinset

variable [CharP F 2] [CharP E 2]

lemma square_preimage {a : F} (hd : m ∣ Fintype.card F+1) : ∃ b : F, b^m = a := by
  obtain ⟨b,hb⟩ := (frobeniusEquiv F 2).surjective a
  refine ⟨b^((Fintype.card F+1)/m),?_⟩
  rw [← pow_mul,Nat.div_mul_cancel hd,pow_succ,FiniteField.pow_card,← sq]
  exact hb

variable [Algebra F E]

omit [CharP F 2] in
lemma trace_zero (hr : finrank F E = 2) {x : E} (hx : x ≠ 0) :
    Algebra.trace F E (x^m) = 0 ↔ x^(m*(Fintype.card F-1)) = 1 := by
  have hf : 1 ≤ Fintype.card F := Fintype.card_pos
  have hh := FiniteField.algebraMap_trace_eq_sum_pow F E (x^m)
  rw [hr,Finset.sum_range_succ,Finset.sum_range_one,Nat.card_eq_fintype_card,pow_zero,pow_one,pow_one] at hh
  have he : x^m+x^m = 0 := by
    rw [← two_mul,show (2:E)=0 by simpa using CharP.cast_eq_zero E 2,zero_mul]
  rw [← (algebraMap F E).injective.eq_iff,map_zero,hh,
    ← he,add_right_inj,pow_mul]
  have hz := pow_ne_zero m hx
  nth_rw 1 [← Nat.sub_add_cancel hf]
  rw [pow_succ]
  exact ⟨fun h => mul_right_cancel₀ hz (h.trans (one_mul _).symm),fun h => by rw [h,one_mul]⟩

omit [CharP F 2] in
lemma zero_count (hr : finrank F E = 2) (he : Fintype.card E = Fintype.card F^2)
    (hm : 0 < m) (hd : m ∣ Fintype.card F+1) :
    (univ.filter fun x : E => Algebra.trace F E (x^m) = 0).card = m*(Fintype.card F-1)+1 := by
  let n := m*(Fintype.card F-1)
  have hf : 1 < Fintype.card F := Fintype.one_lt_card
  have hn : 0 < n := Nat.mul_pos hm (by omega)
  have hd' : n ∣ Fintype.card E - 1 := by
    rw [he,show Fintype.card F^2-1 = (Fintype.card F+1)*(Fintype.card F-1) by
      rw [Nat.mul_sub,mul_one]; ring_nf; omega]
    exact mul_dvd_mul hd dvd_rfl
  have hs : (univ.filter fun x : E => Algebra.trace F E (x^m) = 0) =
      insert 0 (nthRootsFinset n (1:E)) := by
    ext x
    by_cases hx : x=0
    · simp [hx,zero_pow hm.ne']
    simp [trace_zero hr hx,hx,mem_nthRootsFinset hn,n]
  rw [hs,card_insert_of_notMem,roots hn hd']
  simp [mem_nthRootsFinset hn,zero_pow hn.ne']

variable [Algebra (ZMod 2) F] [Algebra (ZMod 2) E] [IsScalarTower (ZMod 2) F E]

omit [CharP F 2] in
lemma line_sum (b : F) :
    ∑ u : F, Families.sign (u*b) = if b=0 then (Fintype.card F:ℝ) else 0 := by
  by_cases hb : b=0
  · simp [hb,Families.sign]
  rw [ite_eq_right hb]
  exact (Equiv.sum_comp (Equiv.mulRight₀ b hb) Families.sign).trans sign_sum

omit [CharP E 2] in
lemma rescale (hd : m ∣ Fintype.card F + 1) {u : F} (hu : u ≠ 0) :
    ∑ x : E, Families.sign (u * Algebra.trace F E (x^m)) = ∑ x : E, Families.sign (x^m) := by
  obtain ⟨b,hb⟩ := square_preimage (a := u) hd
  have hb' : b ≠ 0 := by
    rintro rfl
    have hm : 0 < m := Nat.pos_of_dvd_of_pos hd (by omega)
    exact hu (hb.symm.trans (zero_pow hm.ne'))
  have hn : algebraMap F E b ≠ 0 := fun h => hb' ((algebraMap F E).injective (h.trans (map_zero _).symm))
  refine (sum_congr rfl ?_).trans (Equiv.sum_comp (Equiv.mulLeft₀ _ hn)
    (fun x : E => Families.sign (x^m)))
  intro x _
  change _ = Families.sign ((algebraMap F E b * x)^m)
  rw [mul_pow,← map_pow,hb,← Algebra.smul_def]
  unfold Families.sign
  have htr : Algebra.trace (ZMod 2) F (Algebra.trace F E (u • x^m)) =
      Algebra.trace (ZMod 2) E (u • x^m) := Algebra.trace_trace _
  rw [← htr, map_smul (Algebra.trace F E),smul_eq_mul]

/-- Exact maximal-curve character sum, proved by averaging over base-field
scalars. This avoids a separate maximal-cover theorem. -/
theorem maximal_sum (hr : finrank F E = 2) (he : Fintype.card E = Fintype.card F^2)
    (hd : 2*g+1 ∣ Fintype.card F+1) :
    ∑ x : E, Families.sign (x^(2*g+1)) = 2*g*(Fintype.card F:ℝ) := by
  let m := 2*g+1
  let A (u : F) (x : E) := Families.sign (u * Algebra.trace F E (x^m))
  let R : ℝ := Fintype.card F
  let S := ∑ x : E, Families.sign (x^m)
  have h1 : ∑ u, ∑ x, A u x = R^2 + (R-1)*S := by
    rw [← add_sum_erase _ _ (mem_univ (0:F))]
    have hz : ∑ x, A 0 x = R^2 := by simp [A,R,Families.sign,he]
    rw [hz]
    congr 1
    calc
      _ = ∑ _u ∈ univ.erase (0:F), S := sum_congr rfl fun u hu => rescale hd (mem_erase.mp hu).1
      _ = _ := by rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,nsmul_eq_mul,
                       Nat.cast_sub Fintype.card_pos,Nat.cast_one]
  have h2 : ∑ u, ∑ x, A u x = ((2*g+1:ℝ)*(R-1)+1)*R := by
    rw [sum_comm]
    unfold A
    simp_rw [line_sum]
    rw [← sum_filter,sum_const,zero_count hr he (by omega : 0 < 2*g+1) hd,nsmul_eq_mul]
    simp [R,Nat.cast_sub Fintype.card_pos]
  have hp : 1 < R := by unfold R; exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F)
  change S = 2*g*R
  apply mul_left_cancel₀ (sub_pos.mpr hp).ne'
  linarith

omit [CharP F 2] in
lemma small_odd_field (h : Fintype.card F = 2 ∧ finrank (ZMod 2) F = 1 ∨
    Fintype.card F = 8 ∧ finrank (ZMod 2) F = 3) :
    ∑ x : F, Families.sign (x^7) = 2 - (Fintype.card F:ℝ) := by
  have ht := Algebra.trace_algebraMap (S := F) (1:ZMod 2)
  have hs : Families.sign (1:F) = -1 := by
    unfold Families.sign
    rw [map_one] at ht
    rw [ht]
    rcases h with ⟨_,h1⟩|⟨_,h1⟩ <;> rw [h1] <;> norm_num
    exact_mod_cast (show (3:ZMod 2) ≠ 0 by decide)
  have he (x : F) (hx : x ∈ univ.erase 0) : x^7 = 1 := by
    have hu := FiniteField.pow_card_sub_one_eq_one x (mem_erase.mp hx).1
    rcases h with ⟨h1,_⟩|⟨h1,_⟩
    · rw [h1] at hu; norm_num at hu; simp [hu]
    rw [h1] at hu; exact hu
  rw [← add_sum_erase _ _ (mem_univ (0:F)),sum_congr rfl (fun x hx => congrArg Families.sign (he x hx)),
    hs,sum_const,card_erase_of_mem (mem_univ _),card_univ,nsmul_eq_mul,Nat.cast_sub Fintype.card_pos]
  simp [Families.sign]
  ring

omit [CharP F 2] in
lemma four (h : Fintype.card F = 4) :
    ∑ x : F, Families.sign (x^7) = 0 := by
  have he (x : F) : x^7 = x := by
    have hh := FiniteField.pow_card x
    rw [h] at hh
    calc
      _ = x^4*x^3 := by ring
      _ = x := by rw [hh,← pow_succ']; exact hh
  simp_rw [he]
  exact sign_sum

/-- Newton identities and reciprocity for a genus-three curve over F₂.
The trace recurrence is the logarithmic derivative of the zeta numerator.
For y²+y=x⁷ the three point counts are 3, 5, and 3. -/
structure ThreeData where
  p : ℕ → ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  rank : p 0 = 6
  one : p 1 = 2+1-3
  two : p 2 = 4+1-5
  three : p 3 = 8+1-3
  n1 : p 1 + a = 0
  n2 : p 2 + a*p 1 + 2*b = 0
  n3 : p 3 + a*p 2 + b*p 1 + 3*c = 0
  recur : ∀ t : ℕ, p (t+6) + a*p (t+5) + b*p (t+4) + c*p (t+3)
    + 2*b*p (t+2) + 4*a*p (t+1) + 8*p t = 0

namespace ThreeData
variable (D : ThreeData)

lemma recurrence (t : ℕ) : D.p (t+6) = 2*D.p (t+3) - 8*D.p t := by
  have ha : D.a = 0 := by linarith [D.n1,D.one]
  have hb : D.b = 0 := by have h := D.n2; rw [ha] at h; linarith [D.two]
  have hc : D.c = -2 := by have h := D.n3; rw [ha,hb] at h; linarith [D.three]
  have h := D.recur t
  rw [ha,hb,hc] at h
  linarith

lemma sixth (t : ℕ) : D.p (t+12) = -12*D.p (t+6)-64*D.p t := by
  linarith [D.recurrence (t+6),D.recurrence (t+3),D.recurrence t]

lemma trig {θ : ℝ} (ht : cos θ = -3/4) (t : ℕ) :
    D.p (6*t) = 6*2^(3*t)*cos (t*θ) := by
  induction t using Nat.twoStepInduction with
  | zero => simp [D.rank]
  | one =>
    have h := D.recurrence 0
    norm_num [D.rank,D.three] at h
    norm_num [ht,h]
  | more t h0 h1 =>
    have he := D.sixth (6*t)
    rw [show 6*(t+1)=6*t+6 by ring] at h1
    rw [show 6*(t+2)=6*t+12 by ring,he,h1,h0,show 3*(t+2)=3*t+6 by ring,
      show 3*(t+1)=3*t+3 by ring,pow_add,pow_add]
    have hc : cos (((t:ℝ)+2)*θ) + cos ((t:ℝ)*θ) = 2*cos (((t:ℝ)+1)*θ)*cos θ := by
      rw [show ((t:ℝ)+2)*θ = (t+1)*θ+θ by ring]
      have h2 := Real.cos_sub (((t:ℝ)+1)*θ) θ
      rw [show ((t:ℝ)+1)*θ-θ=t*θ by ring] at h2
      rw [Real.cos_add]; linarith
    rw [ht] at hc
    push_cast
    linear_combination -384 * 2^(3*t) * hc

theorem near {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hρ' : ρ < 1) (T : ℕ) :
    ∃ t : ℕ, T < t ∧ LowerRange 3 ρ ((2:ℝ)^(3*t)) ∧
      (2:ℝ)^(6*t)+(6-ε)*2^(3*t)+1 ≤ 2^(6*t)+1-D.p (6*t) := by
  have h := Real.cos_arccos (x := -(3:ℝ)/4) (by norm_num) (by norm_num)
  obtain ⟨t,ht,hr,hc⟩ := genus_three_sequence h hε hρ hρ' T
  exact ⟨t,ht,hr,by rwa [D.trig h]⟩

end ThreeData

/-- Scholten–Zhu, used in the equivalent normalized-root formulation:
for a smooth hyperelliptic curve in these genera in characteristic two,
at least one normalized root fails to be a root of unity. -/
lemma nonmaximal {m : ℕ} (z : Fin (2*(2^m-1)) → ℂ)
    (hz : ∀ i, ‖z i‖ = (2:ℝ)^s)
    (sz : 2 ≤ m → ∃ i, ∀ t : ℕ, 0 < t → (z i / (2:ℂ)^s)^t ≠ 1)
    (hm : 2 ≤ m) :
    ∑ i, (z i).re ≠ -(2*((2^m-1:ℕ):ℝ)*2^s) := by
  intro he
  obtain ⟨i,hi⟩ := sz hm
  apply hi 2 (by decide)
  rw [maximal_eigenvalues (g := 2^m-1) z hz he i]
  push_cast
  field_simp

end
end InfoTheory.PaperProofs.HigherGenusMdsAgLengths.Binary
