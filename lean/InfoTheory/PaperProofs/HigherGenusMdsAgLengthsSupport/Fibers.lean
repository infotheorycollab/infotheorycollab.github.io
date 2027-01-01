module
public import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Binary

@[expose] public section
namespace InfoTheory.PaperProofs.HigherGenusMdsAgLengths.Fibers
open Finset Families
open scoped Classical
noncomputable section
variable {F : Type*} [Field F] [Fintype F]

def count (u : F → F) (a : F) : ℝ := ((univ.filter fun y => u y = a).card : ℝ)

def points (u f : F → F) : ℝ :=
  ((univ.filter fun p : F × F => u p.2 = f p.1).card : ℝ) + 1

omit [Field F] in
lemma split_count (u f : F → F) :
    points u f = (∑ x, count u (f x)) + 1 := by
  unfold points count
  simp_rw [← sum_boole]
  rw [Fintype.sum_prod_type]

lemma odd (h : ringChar F ≠ 2) (p : Polynomial F) :
    points (· ^ 2) (fun x => p.eval x) = Fintype.card F + 1 + charSum p := by
  have he (a : F) : count (· ^ 2) a = chi a + 1 := by
    have hh := quadraticChar_card_sqrts h a
    rw [show {x : F | x^2 = a}.toFinset = univ.filter (fun x => x^2 = a) by ext; simp] at hh
    unfold count chi
    exact_mod_cast hh
  rw [split_count]
  simp_rw [he]
  simp [sum_add_distrib,charSum]
  ring

variable [CharP F 2] [Algebra (ZMod 2) F]
def AS (x : F) := x^2 + x

lemma fiber (a : F) : count AS a = 1 + sign a := by
  have hu (b : F) : count AS b ≤ 1 + sign b := by
    by_cases h : ∃ x, AS x = b
    · obtain ⟨x,rfl⟩ := h
      have ht := Algebra.trace_eq_of_algEquiv
        (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) F) x
      rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic,ZMod.card] at ht
      have hz : Algebra.trace (ZMod 2) F (AS x) = 0 := by
        rw [AS,map_add,ht,← two_mul,show (2:ZMod 2)=0 by decide,zero_mul]
      have hc : (univ.filter fun y => AS y = AS x) ⊆ {x,x+1} := by
        intro y hy
        have h1 := (mem_filter.mp hy).2
        unfold AS at h1
        have h2 : (2:F)=0 := by simpa using CharP.cast_eq_zero F 2
        have h3 : (y-x)*(y-(x+1))=0 := by
          linear_combination h1 + (x^2-x*y+x-y)*h2
        simp only [mul_eq_zero,sub_eq_zero] at h3
        simpa using h3
      unfold count sign
      rw [ite_eq_left hz]
      exact_mod_cast (card_le_card hc).trans (by simp)
    · push Not at h
      simp [count,h,sign]
      split <;> norm_num
  have he : ∑ b : F, count AS b = ∑ b : F, (1 + sign b) := by
    unfold count
    simp_rw [← sum_boole]
    rw [sum_comm]
    simp [sum_add_distrib,Families.sign_sum]
  exact (hu a).eq_or_lt.resolve_right fun h => (sum_lt_sum
    (fun b _ => hu b) ⟨a,mem_univ _,h⟩).ne he

theorem even (f : F → F) :
    points AS f = Fintype.card F + 1 + ∑ x, sign (f x) := by
  rw [split_count]
  simp_rw [fiber]
  simp [sum_add_distrib]
  ring

theorem odd_extension (h : Fintype.card F = 2 ∧ Module.finrank (ZMod 2) F = 1 ∨
    Fintype.card F = 8 ∧ Module.finrank (ZMod 2) F = 3) :
    points AS (fun x : F => x^7) = 3 := by
  rw [even,Binary.small_odd_field h]
  ring

theorem quadratic_extension (h : Fintype.card F = 4) :
    points AS (fun x : F => x^7) = 5 := by
  rw [even,Binary.four h,h]
  norm_num

theorem maximal {E : Type*} [Field E] [Fintype E] [CharP E 2]
    [Algebra F E] [Algebra (ZMod 2) E] [IsScalarTower (ZMod 2) F E]
    {g : ℕ} (hr : Module.finrank F E = 2) (he : Fintype.card E = Fintype.card F^2)
    (hd : 2*g+1 ∣ Fintype.card F+1) :
    points AS (fun x : E => x^(2*g+1)) =
      (Fintype.card F:ℝ)^2 + 1 + 2*g*Fintype.card F := by
  rw [even,Binary.maximal_sum hr he hd,he,Nat.cast_pow]

def pair (x : ℝ) : ℕ → ℝ
  | 0 => 2
  | 1 => x
  | n+2 => x*pair x (n+1) - 2*pair x n

lemma pair_powers (x : ℝ) (z w : ℂ) (hs : z+w = x) (hp : z*w = 2) (n : ℕ) :
    (pair x n : ℂ) = z^n+w^n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [pair]
  | one => simpa [pair] using hs.symm
  | more n ih ih' =>
    rw [pair]
    push_cast
    rw [ih,ih',← hs,← hp]
    ring

def traces (x y z : ℝ) (n : ℕ) := pair x n + pair y n + pair z n

/-- Expand the product of the three reciprocal quadratic annihilators. -/
lemma product (x y z : ℝ) (n : ℕ) :
    pair x (n+6) - (x+y+z)*pair x (n+5) + (6+x*y+x*z+y*z)*pair x (n+4)
    - (4*(x+y+z)+x*y*z)*pair x (n+3) + 2*(6+x*y+x*z+y*z)*pair x (n+2)
    - 4*(x+y+z)*pair x (n+1) + 8*pair x n = 0 := by
  simp only [pair]
  ring

def from_pairs (x y z : ℝ)
    (h1 : traces x y z 1 = 2+1-3)
    (h2 : traces x y z 2 = 4+1-5)
    (h3 : traces x y z 3 = 8+1-3) : Binary.ThreeData where
  p := traces x y z
  a := -(x+y+z)
  b := 6+x*y+x*z+y*z
  c := -(4*(x+y+z)+x*y*z)
  rank := by norm_num [traces,pair]
  one := h1
  two := h2
  three := h3
  n1 := by simp only [traces,pair]; ring
  n2 := by simp only [traces,pair]; ring
  n3 := by simp only [traces,pair]; ring
  recur n := by
    unfold traces
    linear_combination product x y z n + product y z x n + product z x y n

/-- Only the paired Weil power-sum point formula enters here. The three
initial values, Newton identities and recurrence are consequences. -/
theorem near_points (K : ℕ → Type*) [∀ n, Field (K n)] [∀ n, Fintype (K n)]
    [∀ n, CharP (K n) 2] [∀ n, Algebra (ZMod 2) (K n)]
    (size : ∀ n, 0 < n → Fintype.card (K n) = 2^n)
    (rank : ∀ n, 0 < n → Module.finrank (ZMod 2) (K n) = n)
    (x y z : ℝ)
    (weil : ∀ n, 0 < n → traces x y z n =
      2^n + 1 - points AS (fun u : K n => u^7))
    {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hρ' : ρ < 1) (T : ℕ) :
    ∃ t : ℕ, T < t ∧ LowerRange 3 ρ ((2:ℝ)^(3*t)) ∧
      (2:ℝ)^(6*t)+(6-ε)*2^(3*t)+1 ≤ points AS (fun u : K (6*t) => u^7) := by
  have h1 := odd_extension (F := K 1)
    (.inl ⟨size 1 (by decide), rank 1 (by decide)⟩)
  have h2 := quadratic_extension (F := K 2) (size 2 (by decide))
  have h3 := odd_extension (F := K 3)
    (.inr ⟨size 3 (by decide), rank 3 (by decide)⟩)
  let D := from_pairs x y z (by rw [weil 1 (by decide),h1]; norm_num)
    (by rw [weil 2 (by decide),h2]; norm_num) (by rw [weil 3 (by decide),h3]; norm_num)
  obtain ⟨t,ht,hr,h⟩ := D.near hε hρ hρ' T
  refine ⟨t,ht,hr,?_⟩
  have he : D.p (6*t) = _ := weil (6*t) (by omega)
  rw [he,sub_sub_cancel] at h
  exact h
end
end InfoTheory.PaperProofs.HigherGenusMdsAgLengths.Fibers
