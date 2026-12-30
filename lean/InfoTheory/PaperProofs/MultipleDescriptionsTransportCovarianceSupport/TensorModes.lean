import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.TensorGram

/-! Orthogonality of product modes under an i.i.d. law and the tangent constraints. -/
noncomputable section
open InfoTheory.Bridge
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Tensor

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

def mode (a : Ω → ℝ) (s : Finset (Fin n)) (w : Fin n → Ω) := ∏ i ∈ s, a (w i)

def centered (P : ProbDist Ω) (a : Ω → ℝ) := ∑ u, P.pmf u * a u = 0

theorem orth_mode (P : ProbDist Ω) (a b : Ω → ℝ) (ha : centered P a) (hb : centered P b)
    {r : ℝ} (h : dot P a b = r) :
    orthogonal (iidDist P n) (mode a) (mode b) (fun s => r^s.card) := by
  intro s t
  let G (i : Fin n) (u : Ω) := P.pmf u *
    ((if i ∈ s then a u else 1) * (if i ∈ t then b u else 1))
  have he : dot (iidDist P n) (mode a s) (mode b t) = ∏ i, ∑ u, G i u := by
    rw [Fintype.prod_sum G]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [G, Finset.prod_mul_distrib, Fintype.prod_ite_mem, iidDist, mode]
  rw [he]
  split
  · rename_i e
    subst t
    calc
      _ = ∏ i, (if i ∈ s then r else 1) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hi : i ∈ s
        · simpa [G, hi, dot] using h
        simp [G, hi, P.sum_one]
      _ = _ := by rw [Fintype.prod_ite_mem s (fun _ => r), Finset.prod_const]
  · rename_i e
    obtain ⟨i,hi⟩ := not_forall.mp (mt Finset.ext e)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    by_cases hs : i ∈ s <;> by_cases ht : i ∈ t
    · exact (hi (iff_of_true hs ht)).elim
    · simpa [G,hs,ht,centered] using ha
    · simpa [G,hs,ht,centered] using hb
    · exact (hi (iff_of_false hs ht)).elim

def tangent (P : ProbDist Ω) (f : (Fin n → Ω) → ℝ) :=
  (∑ w, (iidDist P n).pmf w * f w) = 0 ∧
    ∀ (i : Fin n) (g : Ω → ℝ), dot (iidDist P n) f (fun w => g (w i)) = 0

theorem tangent_zero {P : ProbDist Ω} {f : (Fin n → Ω) → ℝ} (h : tangent P f)
    (a : Ω → ℝ) (s : Finset (Fin n)) (hs : s.card < 2) :
    dot (iidDist P n) f (mode a s) = 0 := by
  by_cases he : s = ∅
  · simpa [he,dot,mode] using h.1
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp (show s.card = 1 by
    have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
    omega)
  simpa [hi,dot,mode] using h.2 i a

def energy (P : ProbDist Ω) (a : Ω → ℝ) (f : (Fin n → Ω) → ℝ) :=
  ∑ s : Finset (Fin n), dot (iidDist P n) f (mode a s)^2

structure Frame (P : ProbDist Ω) (a b x : Ω → ℝ) (r c : ℝ) : Prop where
  ma : centered P a
  mb : centered P b
  mx : centered P x
  aa : dot P a a = 1
  bb : dot P b b = 1
  xx : dot P x x = 1
  ab : dot P a b = r
  ax : dot P a x = c
  bx : dot P b x = c

theorem mode_bound {P : ProbDist Ω} {a b x : Ω → ℝ} {r c : ℝ}
    (h : Frame P a b x r c) {d : ℝ} (h₀ : 0 ≤ d) (hd : d < 1)
    (hb : ∀ l : ℕ, 2 ≤ l → l ≤ n → d ≤ min (r^l) (c^(2*l) - r^l))
    {f : (Fin n → Ω) → ℝ} (hf : tangent P f) :
    d * dot (iidDist P n) f f ≤ dot (iidDist P n) f f + energy P x f -
      energy P a f - energy P b f := by
  apply spectral (iidDist P n) (mode a) (mode b) (mode x)
    (fun s => r^s.card) (fun s => c^s.card)
    (by simpa using orth_mode (n := n) P a a h.ma h.ma h.aa)
    (by simpa using orth_mode (n := n) P b b h.mb h.mb h.bb)
    (by simpa using orth_mode (n := n) P x x h.mx h.mx h.xx)
    (orth_mode P a b h.ma h.mb h.ab) (orth_mode P a x h.ma h.mx h.ax)
    (orth_mode P b x h.mb h.mx h.bx) f h₀ hd
  intro s
  rcases lt_or_ge s.card 2 with hs|hs
  · exact Or.inr ⟨tangent_zero hf a s hs,tangent_zero hf b s hs⟩
  left
  rw [← pow_mul, Nat.mul_comm s.card]
  exact le_min_iff.mp (hb s.card hs (by simpa using Finset.card_le_univ s))

run_cmd do
  for result in [``orth_mode, ``tangent_zero, ``mode_bound] do
    let extra := (← Lean.collectAxioms result).filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Tensor
