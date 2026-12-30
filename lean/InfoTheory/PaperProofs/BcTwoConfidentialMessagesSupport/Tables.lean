import InfoTheory.Bridge.ChannelCoding

/-!
Entropy functionals on unnormalized nonnegative tables. A table `m v₁ v₂ x` carries the joint
mass of two auxiliaries and the channel input. All functionals are homogeneous of degree one, so
averages over conditioning events become plain sums and no event of probability zero is excluded.
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace InfoTheory.PaperProofs.BcTwoConfidentialMessages
open InfoTheory InfoTheory.Bridge

variable {X X' Y Z Y' Z' V V₁ V₂ : Type} [Fintype X] [Fintype X'] [Fintype Y] [Fintype Z]
  [Fintype Y'] [Fintype Z'] [Fintype V] [Fintype V₁] [Fintype V₂]

/-- Unnormalized entropy of a vector. -/
def ent (v : Y → ℝ) : ℝ := ∑ y, negPLogP (v y)

/-- Total mass. -/
def mass (v : X → ℝ) : ℝ := ∑ x, v x

/-- Channel output vector. -/
def out (A : DMC X Y) (v : X → ℝ) (y : Y) : ℝ := ∑ x, v x * A.trans x y

/-- `H(Y) - H(Z)` for the outputs of two channels with a common input vector. -/
def gam (A : DMC X Y) (B : DMC X Z) (v : X → ℝ) : ℝ := ent (out A v) - ent (out B v)

lemma mass_nonneg {v : X → ℝ} (hv : 0 ≤ v) : 0 ≤ mass v := Finset.sum_nonneg fun x _ => hv x

lemma mass_sum {ι : Type} (s : Finset ι) (v : ι → X → ℝ) :
    mass (∑ i ∈ s, v i) = ∑ i ∈ s, mass (v i) := by
  simp only [mass, Finset.sum_apply]; exact Finset.sum_comm

lemma mass_smul (c : ℝ) (v : X → ℝ) : mass (c • v) = c * mass v := by
  simp [mass, Finset.mul_sum]

lemma eq_zero_of_mass {v : X → ℝ} (hv : 0 ≤ v) (h : mass v = 0) : v = 0 := by
  funext x
  exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hv x).mp h x (Finset.mem_univ x)

lemma out_nonneg (A : DMC X Y) {v : X → ℝ} (hv : 0 ≤ v) : 0 ≤ out A v :=
  fun y => Finset.sum_nonneg fun x _ => mul_nonneg (hv x) (A.nonneg x y)

lemma mass_out (A : DMC X Y) (v : X → ℝ) : mass (out A v) = mass v := by
  unfold mass out
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, A.sum_one, mul_one]

lemma out_sum {ι : Type} (A : DMC X Y) (s : Finset ι) (v : ι → X → ℝ) :
    out A (∑ i ∈ s, v i) = ∑ i ∈ s, out A (v i) := by
  funext y
  simp only [out, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

lemma out_smul (A : DMC X Y) (c : ℝ) (v : X → ℝ) : out A (c • v) = c • out A v := by
  funext y
  simp [out, Finset.mul_sum, mul_assoc]

lemma ent_smul {c : ℝ} (hc : 0 ≤ c) {v : Y → ℝ} (hv : 0 ≤ v) :
    ent (c • v) = c * ent v + mass v * negPLogP c := by
  simp only [ent, mass, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => negPLogP_mul hc (hv y)

@[simp] lemma ent_zero : ent (0 : Y → ℝ) = 0 := by simp [ent, negPLogP]

lemma out_zero (A : DMC X Y) : out A 0 = 0 := by funext y; simp [out]

@[simp] lemma gam_zero (A : DMC X Y) (B : DMC X Z) : gam A B 0 = 0 := by
  simp [gam, out_zero]

lemma gam_smul (A : DMC X Y) (B : DMC X Z) {c : ℝ} (hc : 0 ≤ c) {v : X → ℝ} (hv : 0 ≤ v) :
    gam A B (c • v) = c * gam A B v := by
  unfold gam
  rw [out_smul, out_smul, ent_smul hc (out_nonneg A hv), ent_smul hc (out_nonneg B hv),
    mass_out, mass_out]
  ring

lemma gam_swap (A : DMC X Y) (B : DMC X Z) (v : X → ℝ) : gam B A v = -gam A B v := by
  unfold gam; ring

/-! ### The four table sums -/

/-- No auxiliary is conditioned on. -/
def D0 (G : (X → ℝ) → ℝ) (m : V₁ → V₂ → X → ℝ) : ℝ := G (∑ a, ∑ b, m a b)
/-- Condition on `V₁`. -/
def D1 (G : (X → ℝ) → ℝ) (m : V₁ → V₂ → X → ℝ) : ℝ := ∑ a, G (∑ b, m a b)
/-- Condition on `V₂`. -/
def D2 (G : (X → ℝ) → ℝ) (m : V₁ → V₂ → X → ℝ) : ℝ := ∑ b, G (∑ a, m a b)
/-- Condition on `(V₁, V₂)`. -/
def D3 (G : (X → ℝ) → ℝ) (m : V₁ → V₂ → X → ℝ) : ℝ := ∑ a, ∑ b, G (m a b)

/-- Mass of a table. -/
def tmass (m : V₁ → V₂ → X → ℝ) : ℝ := ∑ a, ∑ b, mass (m a b)

/-- `I(V₁;V₂|Y)`. -/
def pen (A : DMC X Y) (m : V₁ → V₂ → X → ℝ) : ℝ :=
  D1 (fun v => ent (out A v)) m + D2 (fun v => ent (out A v)) m
    - D0 (fun v => ent (out A v)) m - D3 (fun v => ent (out A v)) m

/-- The relaxed first rate `I(V₁;Y|V₂) - I(V₁;Z|V₂)`. -/
def relax1 (A : DMC X Y) (B : DMC X Z) (m : V₁ → V₂ → X → ℝ) : ℝ :=
  D2 (gam A B) m - D3 (gam A B) m
/-- The relaxed second rate `I(V₂;Z) - I(V₂;Y)`. -/
def relax2 (A : DMC X Y) (B : DMC X Z) (m : V₁ → V₂ → X → ℝ) : ℝ :=
  D2 (gam A B) m - D0 (gam A B) m
/-- The first inner-bound rate `I(V₁;Y) - I(V₁;V₂,Z)`. -/
def rate1 (A : DMC X Y) (B : DMC X Z) (m : V₁ → V₂ → X → ℝ) : ℝ := relax1 A B m - pen A m
/-- The second inner-bound rate `I(V₂;Z) - I(V₂;V₁,Y)`. -/
def rate2 (A : DMC X Y) (B : DMC X Z) (m : V₁ → V₂ → X → ℝ) : ℝ := relax2 A B m - pen A m

lemma D0_swap (G : (X → ℝ) → ℝ) (m : V₁ → V₂ → X → ℝ) :
    D0 G (fun b a => m a b) = D0 G m := by unfold D0; rw [Finset.sum_comm]
lemma D1_swap (G : (X → ℝ) → ℝ) (m : V₁ → V₂ → X → ℝ) :
    D1 G (fun b a => m a b) = D2 G m := rfl
lemma D2_swap (G : (X → ℝ) → ℝ) (m : V₁ → V₂ → X → ℝ) :
    D2 G (fun b a => m a b) = D1 G m := rfl
lemma D3_swap (G : (X → ℝ) → ℝ) (m : V₁ → V₂ → X → ℝ) :
    D3 G (fun b a => m a b) = D3 G m := by unfold D3; rw [Finset.sum_comm]

lemma pen_swap (A : DMC X Y) (m : V₁ → V₂ → X → ℝ) : pen A (fun b a => m a b) = pen A m := by
  unfold pen
  rw [D0_swap, D3_swap]
  have h1 := D1_swap (fun v => ent (out A v)) m
  have h2 := D2_swap (fun v => ent (out A v)) m
  linarith

lemma D_gam (A : DMC X Y) (B : DMC X Z) (m : V₁ → V₂ → X → ℝ) :
    pen A m - pen B m = D1 (gam A B) m + D2 (gam A B) m - D0 (gam A B) m - D3 (gam A B) m := by
  simp only [pen, D0, D1, D2, D3, gam, Finset.sum_sub_distrib]; ring

/-- The first rate in the form used with the second receiver's penalty. -/
lemma rate1_eq (A : DMC X Y) (B : DMC X Z) (m : V₁ → V₂ → X → ℝ) :
    rate1 A B m = D0 (gam A B) m - D1 (gam A B) m - pen B m := by
  have := D_gam A B m; unfold rate1 relax1; linarith

lemma rate2_eq (A : DMC X Y) (B : DMC X Z) (m : V₁ → V₂ → X → ℝ) :
    rate2 A B m = D3 (gam A B) m - D1 (gam A B) m - pen B m := by
  have := D_gam A B m; unfold rate2 relax2; linarith

lemma D_neg (G H : (X → ℝ) → ℝ) (h : ∀ v, H v = -G v) (m : V₁ → V₂ → X → ℝ) :
    D0 H m = -D0 G m ∧ D1 H m = -D1 G m ∧ D2 H m = -D2 G m ∧ D3 H m = -D3 G m := by
  simp [D0, D1, D2, D3, h]

/-- Exchanging the receivers exchanges the two rates. -/
lemma rate_swap (A : DMC X Y) (B : DMC X Z) (m : V₁ → V₂ → X → ℝ) :
    rate1 B A (fun b a => m a b) = rate2 A B m ∧ rate2 B A (fun b a => m a b) = rate1 A B m := by
  obtain ⟨h0, h1, h2, h3⟩ := D_neg (gam A B) (gam B A) (gam_swap A B) m
  rw [rate2_eq A B, rate1_eq A B]
  unfold rate1 rate2 relax1 relax2
  rw [pen_swap, D0_swap, D2_swap, D3_swap, h0, h1, h3]
  constructor <;> ring

/-! ### Nonnegativity of conditional mutual information -/

/-- Unnormalized mutual information of a matrix. -/
def mi (t : V₁ → V₂ → ℝ) : ℝ :=
  ∑ a, negPLogP (∑ b, t a b) + ∑ b, negPLogP (∑ a, t a b)
    - ∑ a, ∑ b, negPLogP (t a b) - negPLogP (∑ a, ∑ b, t a b)

lemma mi_nonneg (t : V₁ → V₂ → ℝ) (ht : ∀ a b, 0 ≤ t a b) : 0 ≤ mi t := by
  set c := ∑ a, ∑ b, t a b with hc
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ht a b
  rcases hc0.eq_or_lt with h | h
  · have hz : ∀ a b, t a b = 0 := by
      intro a b
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => ht a b).mp (hc.symm.trans h.symm) a (Finset.mem_univ a)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ => ht a b).mp h1 b (Finset.mem_univ b)
    simp [mi, hz, negPLogP]
  · let P : ProbDist (V₁ × V₂) :=
      { pmf := fun p => t p.1 p.2 / c
        nonneg := fun p => div_nonneg (ht _ _) hc0
        sum_one := by
          rw [← Finset.sum_div, Fintype.sum_prod_type, ← hc]; exact div_self h.ne' }
    have hP : ∀ a b, t a b = c * P.pmf (a, b) := fun a b => (mul_div_cancel₀ _ h.ne').symm
    have hs : ∑ a, ∑ b, P.pmf (a, b) = 1 := by
      rw [← Fintype.sum_prod_type']; exact P.sum_one
    have hs' : ∑ b, ∑ a, P.pmf (a, b) = 1 := by rw [Finset.sum_comm]; exact hs
    have key : mi t = c * mutualInfo P := by
      unfold mi mutualInfo shannonEntropy
      simp only [hP, ← Finset.mul_sum, hs, mul_one]
      have e1 : ∀ a, negPLogP (c * ∑ b, P.pmf (a, b)) =
          c * negPLogP (∑ b, P.pmf (a, b)) + (∑ b, P.pmf (a, b)) * negPLogP c := fun a =>
        negPLogP_mul hc0 (Finset.sum_nonneg fun b _ => P.nonneg _)
      have e2 : ∀ b, negPLogP (c * ∑ a, P.pmf (a, b)) =
          c * negPLogP (∑ a, P.pmf (a, b)) + (∑ a, P.pmf (a, b)) * negPLogP c := fun b =>
        negPLogP_mul hc0 (Finset.sum_nonneg fun a _ => P.nonneg _)
      have e3 : ∀ a b, negPLogP (c * P.pmf (a, b)) =
          c * negPLogP (P.pmf (a, b)) + P.pmf (a, b) * negPLogP c := fun a b =>
        negPLogP_mul hc0 (P.nonneg _)
      simp only [e1, e2, e3, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hs, hs',
        Fintype.sum_prod_type, ProbDist.fst, ProbDist.snd]
      ring
    rw [key]; exact mul_nonneg hc0 (mutualInfo_nonneg P)

lemma pen_eq_mi (A : DMC X Y) (m : V₁ → V₂ → X → ℝ) :
    pen A m = ∑ y, mi (fun a b => out A (m a b) y) := by
  simp only [pen, D0, D1, D2, D3, ent, mi, out_sum, Finset.sum_apply, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun a y => negPLogP (∑ b, out A (m a b) y)),
    Finset.sum_comm (f := fun b y => negPLogP (∑ a, out A (m a b) y))]
  have : ∑ a, ∑ b, ∑ y, negPLogP (out A (m a b) y) =
      ∑ y, ∑ a, ∑ b, negPLogP (out A (m a b) y) := by
    rw [Finset.sum_comm (s := (Finset.univ : Finset Y))]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [this]; ring

lemma pen_nonneg (A : DMC X Y) {m : V₁ → V₂ → X → ℝ} (hm : ∀ a b, 0 ≤ m a b) : 0 ≤ pen A m := by
  rw [pen_eq_mi]
  exact Finset.sum_nonneg fun y _ => mi_nonneg _ fun a b => out_nonneg A (hm a b) y

/-! ### Linear images of tables -/

lemma D_tele {I : Type} [Fintype I] {G : (X → ℝ) → ℝ} {H : (X' → ℝ) → ℝ}
    (S : I → (X' → ℝ) →ₗ[ℝ] (X → ℝ)) (h : ∀ v, H v = ∑ i, G (S i v)) (m : V₁ → V₂ → X' → ℝ) :
    D0 H m = ∑ i, D0 G (fun a b => S i (m a b)) ∧ D1 H m = ∑ i, D1 G (fun a b => S i (m a b)) ∧
    D2 H m = ∑ i, D2 G (fun a b => S i (m a b)) ∧ D3 H m = ∑ i, D3 G (fun a b => S i (m a b)) := by
  simp only [D0, D1, D2, D3, h, map_sum]
  refine ⟨trivial, Finset.sum_comm, Finset.sum_comm, ?_⟩
  rw [Finset.sum_comm (s := (Finset.univ : Finset I))]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

end InfoTheory.PaperProofs.BcTwoConfidentialMessages
