module

public import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Histogram

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
open Real Finset
open scoped Classical
variable {k n : ℕ} {α β : Type*}

def BinaryMass (x : ℝ) := ∃ n : ℕ, ∃ z : ℤ, x * 2^n = z

namespace BinaryMass
variable {x y : ℝ}

theorem grow (n : ℕ) (z : ℤ) (h : x*2^n = z) {m : ℕ} (hm : n ≤ m) :
    ∃ w : ℤ, x*2^m = w := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hm
  refine ⟨z*2^a,?_⟩
  push_cast
  rw [pow_add,← mul_assoc,h]

theorem integer (z : ℤ) : BinaryMass z := ⟨0,z,by simp⟩
theorem zero : BinaryMass 0 := ⟨0,0,by simp⟩
theorem one : BinaryMass 1 := ⟨0,1,by simp⟩

theorem add (hx : BinaryMass x) (hy : BinaryMass y) : BinaryMass (x+y) := by
  obtain ⟨m,u,hu⟩ := hx
  obtain ⟨n,v,hv⟩ := hy
  obtain ⟨a,ha⟩ := grow m u hu (le_max_left m n)
  obtain ⟨b,hb⟩ := grow n v hv (le_max_right m n)
  exact ⟨max m n,a+b,by rw [add_mul,ha,hb,Int.cast_add]⟩

theorem neg (hx : BinaryMass x) : BinaryMass (-x) := by
  obtain ⟨m,u,hu⟩ := hx
  exact ⟨m,-u,by rw [neg_mul,hu,Int.cast_neg]⟩

theorem mul (hx : BinaryMass x) (hy : BinaryMass y) : BinaryMass (x*y) := by
  obtain ⟨m,u,hu⟩ := hx
  obtain ⟨n,v,hv⟩ := hy
  exact ⟨m+n,u*v,by rw [pow_add,mul_mul_mul_comm,hu,hv,Int.cast_mul]⟩

theorem sum {s : Finset α} {f : α → ℝ} (h : ∀ i, BinaryMass (f i)) :
    BinaryMass (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert a s ha ih => rw [sum_insert ha];exact (h a).add ih

theorem prod {s : Finset α} {f : α → ℝ} (h : ∀ i, BinaryMass (f i)) :
    BinaryMass (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using one
  | @insert a s ha ih => rw [prod_insert ha];exact (h a).mul ih

open HSPM

theorem pack [Fintype α] (p : Pack α k) (x : α) : BinaryMass (p.emit x) := by
  apply sum
  intro j
  split
  · refine ⟨p.d+p.r+k,(p.freq j.1 : ℤ),?_⟩
    rw [Pack.wt,pow_add,pow_add,div_mul_cancel₀ _ (by positivity),Int.cast_natCast]
  exact zero

theorem emitted [Fintype α] (G : Finset β) (u : (Fin n → α) → β)
    (Q : α → ℝ) (hq : ∀ a,BinaryMass (Q a)) (s : β → Pack (Fin n → α) k) (i : β)
    (t : ℕ) (x : Fin n → α) :
    BinaryMass (draw G (bucket u (joint Q n)) (fun j => (s j).emit) i t x) := by
  have hb (j) : BinaryMass (bucket u (joint Q n) j) :=
    sum fun v => prod fun z => hq (v z)
  induction t with
  | zero => exact pack (s i) x
  | succ t ih =>
    rw [draw,sub_eq_add_neg]
    exact add (sum fun j => (hb j).mul (pack (s j) x)) ((one.add (sum hb).neg).mul ih)

theorem common [Fintype α] {P : α → ℝ} (hp : ∀ a, 0 ≤ P a) (h : ∀ a,BinaryMass (P a)) :
    ∃ r : ℕ, ∀ a, ∃ c : ℕ, P a*2^r = c := by
  choose m z hz using h
  refine ⟨univ.sup m,fun a => ?_⟩
  obtain ⟨w,hw⟩ := grow _ _ (hz a) (le_sup (f := m) (mem_univ a))
  have hw' : 0 ≤ (w:ℝ) := hw ▸ mul_nonneg (hp a) (by positivity)
  exact ⟨w.toNat, hw.trans (by rw [← Int.cast_natCast,Int.toNat_of_nonneg
    (show 0 ≤ w by exact_mod_cast hw')])⟩

end BinaryMass

variable [Fintype α] {R : α → ℝ}

/-- A finite binary experiment with a deterministic uniform inverse. -/
def BitLaw (R : α → ℝ) (k : ℕ) := Decodes R k ∧ ∀ x,BinaryMass (R x)

/-- Exact encoder from message and independent uniform bits. The equality for
all real test functions specifies the whole output distribution. -/
theorem BitLaw.encoder (h : BitLaw R k) (hp : ∀ x, 0 ≤ R x) :
    ∃ (r : ℕ) (f : Bits k → Bits r → α) (g : α → Bits k),
      (∀ u v,g (f u v) = u) ∧
      ∀ φ : α → ℝ, (∑ u,∑ v,φ (f u v))/((2:ℝ)^k*2^r) = ∑ x,R x*φ x := by
  obtain ⟨⟨g,hg⟩,hb⟩ := h
  obtain ⟨r,hr⟩ := BinaryMass.common hp hb
  choose c hc using hr
  let m := fun (u : Bits k) (x : α) => if g x=u then c x*2^k else 0
  have hm (u : Bits k) (x : α) : (m u x : ℝ) =
      (if g x=u then R x else 0)*(2^k*2^r) := by
    unfold m
    split <;> simp [←hc x]; ring
  let I := fun u => Σ x, Fin (m u x)
  have hi (u) : Fintype.card (Bits r) = Fintype.card (I u) := by
    simp only [Bits,I,Fintype.card_sigma,Fintype.card_fin,Fintype.card_fun,Fintype.card_bool]
    suffices (2:ℝ)^r = ∑ x,(m u x:ℝ) by exact_mod_cast this
    simp_rw [hm,← sum_mul,hg]
    field_simp
  let E := fun u => Fintype.equivOfCardEq (hi u)
  refine ⟨r,fun u v => (E u v).1,g,?_,?_⟩
  · intro u v
    have hlt := (E u v).2.isLt
    by_contra hne
    simp [m,hne] at hlt
  intro φ
  have he (u) : (∑ v,φ (E u v).1) = ∑ x,(m u x:ℝ)*φ x := by
    rw [Equiv.sum_comp (E u) (fun z => φ z.1)]
    simp [I,Fintype.sum_sigma]
  simp_rw [he]
  rw [sum_comm,Finset.sum_div]
  refine sum_congr rfl fun x _ => ?_
  simp_rw [hm,←sum_mul]
  simp
  field_simp

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
