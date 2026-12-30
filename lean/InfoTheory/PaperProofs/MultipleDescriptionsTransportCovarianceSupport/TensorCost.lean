import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.TensorSlice

/-! The four-divergence formula and its second variation in bits. -/
noncomputable section
open InfoTheory.Bridge Real
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Tensor

variable {n : ℕ}
abbrev Block (n : ℕ) := Fin n → Pair

def unzip (n : ℕ) : Block n ≃ ((Fin n → Bool) × (Fin n → Bool)) where
  toFun w := (coord left w,coord right w)
  invFun z i := (z.1 i,z.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

def cost (Q : ProbDist (Block n)) :=
  n - shannonEntropy (Q.map (coord either)) + mutualInfo (Q.map (unzip n))

theorem law_ext {A : Type*} [Fintype A] {P Q : ProbDist A}
    (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P; cases Q; congr; exact funext h

theorem cost_entropy (Q : ProbDist (Block n)) :
    cost Q = n - shannonEntropy (Q.map (coord either)) +
      (shannonEntropy (Q.map (coord left)) + shannonEntropy (Q.map (coord right)) - shannonEntropy Q) := by
  classical
  let U := Q.map (unzip n)
  have hl : U.map Prod.fst = U.fst := by
    apply law_ext
    intro a
    unfold ProbDist.map ProbDist.fst; dsimp only
    rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
    · simp
    · intro a' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hr : U.map Prod.snd = U.snd := by
    apply law_ext
    intro a
    unfold ProbDist.map ProbDist.snd; dsimp only
    rw [Fintype.sum_prod_type_right, Finset.sum_eq_single a]
    · simp
    · intro a' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold U at hl hr
  rw [cost, mutualInfo, ← hl, ← hr, map_comp_eq, map_comp_eq, shannonEntropy_map_equiv]
  rfl

def projected (P : ProbDist Pair) (Q : ProbDist (Block n)) (v : Pair → Bool) :=
  klDivergence (Q.map (coord v)) (iidDist (P.map v) n)

def hessian (P : ProbDist Pair) (f : Block n → ℝ) :=
  dot (iidDist P n) f f + energy P (standard P either) f -
    energy P (standard P left) f - energy P (standard P right) f

variable {D p : ℝ}

theorem exact_cost (h : Slice D p) {Q : ProbDist (Block n)} (hq : fixed h.law Q) :
    cost Q - cost (iidDist h.law n) =
    klDivergence Q (iidDist h.law n) + projected h.law Q either -
      projected h.law Q left - projected h.law Q right := by
  simp only [cost_entropy, projected, product_map, deficit h.law_full hq,
    deficit h.either_full (fixed_map hq either), deficit h.left_full (fixed_map hq left),
    deficit h.right_full (fixed_map hq right)]
  ring

theorem projected_error {P : ProbDist Pair} (hp : full P) (Q : ProbDist (Block n))
    {t : ℝ} (ht : t ≤ 1/2) (hb : ∀ w, |shift (iidDist P n) Q w| ≤ t)
    {v : Pair → Bool} (hv : full (P.map v)) :
    |log 2 * projected P Q v - energy P (standard P v) (shift (iidDist P n) Q) / 2| ≤ t^3 := by
  have hf : full ((iidDist P n).map (coord v)) := by rw [product_map]; exact product_full hv
  have hg := shift_bound (product_full hp) Q (coord v) hf hb
  rw [product_map] at hg
  rw [projected, ← projection_energy hp Q v hv]
  simp only [dot, ← sq]
  exact Divergence.kl_expansion _ _ _ (product_full hv)
    (shift_eq (product_full hv) _) ht hg

theorem quadratic (h : Slice D p) {Q : ProbDist (Block n)} (hq : fixed h.law Q)
    {t : ℝ} (ht : t ≤ 1/2) (hb : ∀ w, |shift (iidDist h.law n) Q w| ≤ t) :
    |log 2 * (cost Q - cost (iidDist h.law n)) -
      hessian h.law (shift (iidDist h.law n) Q) / 2| ≤ 4*t^3 := by
  have he := abs_le.mp (Divergence.kl_expansion _ _ _ (product_full h.law_full)
    (shift_eq (product_full h.law_full) Q) ht hb)
  have he₁ := abs_le.mp (projected_error h.law_full Q ht hb h.left_full)
  have he₂ := abs_le.mp (projected_error h.law_full Q ht hb h.right_full)
  have he₃ := abs_le.mp (projected_error h.law_full Q ht hb h.either_full)
  rw [exact_cost h hq, hessian, abs_le]
  simp only [dot, ← sq]
  constructor <;> linarith

run_cmd do
  for result in [``cost_entropy, ``exact_cost, ``projected_error, ``quadratic] do
    let extra := (← Lean.collectAxioms result).filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Tensor
