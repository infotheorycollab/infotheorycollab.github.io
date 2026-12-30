import InfoTheory.PaperProofs.KornerMartonModuloSumSupport.Hellinger
import InfoTheory.Problems.KornerMartonModuloSum

/-!
# Entropy calculus and the Ahlswede–Han objective

`ent P f` is the entropy (bits) of the random variable `f` on the finite probability space `P`.
`coreJoint p L M` is the joint law of `((X, Y), (U, V))` with `(X, Y) ~ p`, `U` drawn from `L X`
and `V` drawn from `M Y` (the Markov chain `U - X - Y - V`).
-/

open scoped BigOperators
open InfoTheory.Bridge InfoTheory.Known

namespace InfoTheory.PaperProofs.KornerMartonModuloSum

section Calculus

variable {Ω α β γ δ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

/-- Entropy in bits of the random variable `f` under `P`. -/
noncomputable def ent (P : ProbDist Ω) (f : Ω → α) : ℝ := shannonEntropy (P.map f)

lemma probDist_ext {P Q : ProbDist α} (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P; cases Q; congr; exact funext h

lemma map_expect (P : ProbDist Ω) (f : Ω → α) (φ : α → ℝ) :
    ∑ a, (P.map f).pmf a * φ a = ∑ ω, P.pmf ω * φ (f ω) := by
  classical
  have h : ∀ a, (P.map f).pmf a * φ a = ∑ ω, if f ω = a then P.pmf ω * φ (f ω) else 0 := by
    intro a
    unfold ProbDist.map
    dsimp only
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs with h
    · rw [h]
    · simp
  simp_rw [h]
  rw [Finset.sum_comm]
  simp

lemma ext_of_expect {P Q : ProbDist α} (h : ∀ φ : α → ℝ, ∑ a, P.pmf a * φ a = ∑ a, Q.pmf a * φ a) :
    P = Q := by
  classical
  refine probDist_ext fun a => ?_
  have := h (fun b => if b = a then 1 else 0)
  simpa using this

/-- `P.map f = Q` as soon as all expectations agree. -/
lemma map_eq_of_expect {P : ProbDist Ω} {f : Ω → α} {Q : ProbDist α}
    (h : ∀ φ : α → ℝ, ∑ ω, P.pmf ω * φ (f ω) = ∑ a, Q.pmf a * φ a) : P.map f = Q :=
  ext_of_expect fun φ => (map_expect P f φ).trans (h φ)

lemma map_pmf_of_expect {P : ProbDist Ω} {f : Ω → α} {q : α → ℝ}
    (h : ∀ φ : α → ℝ, ∑ ω, P.pmf ω * φ (f ω) = ∑ a, q a * φ a) (a : α) : (P.map f).pmf a = q a := by
  classical
  have := (map_expect P f (fun b => if b = a then 1 else 0)).trans (h (fun b => if b = a then 1 else 0))
  simpa using this

lemma ent_map (P : ProbDist Ω) (f : Ω → α) (g : α → β) : ent (P.map f) g = ent P (g ∘ f) := by
  unfold ent; rw [map_comp_eq]

lemma map_id' (P : ProbDist Ω) : P.map (fun ω => ω) = P :=
  map_eq_of_expect fun _ => rfl

lemma ent_id (P : ProbDist Ω) : ent P (fun ω => ω) = shannonEntropy P := by
  unfold ent; rw [map_id']

lemma ent_comp_le (P : ProbDist Ω) (f : Ω → α) (g : α → β) : ent P (g ∘ f) ≤ ent P f := by
  unfold ent; rw [← map_comp_eq]; exact shannonEntropy_map_le g _

/-- A random variable that is a function of another has smaller entropy. -/
lemma ent_le_of_fun (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (k : α → β)
    (h : ∀ ω, g ω = k (f ω)) : ent P g ≤ ent P f := by
  have : g = k ∘ f := funext h
  rw [this]; exact ent_comp_le P f k

lemma ent_eq_of_fun (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (k : α → β) (k' : β → α)
    (h : ∀ ω, g ω = k (f ω)) (h' : ∀ ω, f ω = k' (g ω)) : ent P f = ent P g :=
  le_antisymm (ent_le_of_fun P g f k' h') (ent_le_of_fun P f g k h)

/-- Submodularity: `H(A,C) + H(B,C) ≥ H(A,B,C) + H(C)`. -/
lemma ent_submod (P : ProbDist Ω) (A : Ω → α) (B : Ω → β) (C : Ω → γ) :
    ent P (fun ω => (A ω, B ω, C ω)) + ent P C ≤
      ent P (fun ω => (A ω, C ω)) + ent P (fun ω => (B ω, C ω)) := by
  have h := condMutualInfo_nonneg (P.map (fun ω => (A ω, B ω, C ω)))
  unfold condMutualInfo at h
  simp only [map_comp_eq] at h
  simp only [Function.comp_def] at h
  unfold ent
  linarith

lemma ent_nonneg (P : ProbDist Ω) (f : Ω → α) : 0 ≤ ent P f := shannonEntropy_nonneg _

lemma ent_subadd (P : ProbDist Ω) (A : Ω → α) (B : Ω → β) :
    ent P (fun ω => (A ω, B ω)) ≤ ent P A + ent P B := by
  have h := mutualInfo_nonneg (P.map (fun ω => (A ω, B ω)))
  unfold mutualInfo at h
  have h1 : (P.map (fun ω => (A ω, B ω))).fst = P.map A := by
    refine (map_eq_of_expect fun φ => ?_).symm
    have := map_expect P (fun ω => (A ω, B ω)) (fun t => φ t.1)
    simp only at this
    rw [← this, Fintype.sum_prod_type]
    simp [ProbDist.fst, Finset.sum_mul]
  have h2 : (P.map (fun ω => (A ω, B ω))).snd = P.map B := by
    refine (map_eq_of_expect fun φ => ?_).symm
    have := map_expect P (fun ω => (A ω, B ω)) (fun t => φ t.2)
    simp only at this
    rw [← this, Fintype.sum_prod_type_right]
    simp [ProbDist.snd, Finset.sum_mul]
  rw [h1, h2] at h
  unfold ent; linarith

lemma fst_eq_map (P : ProbDist (α × β)) : P.fst = P.map Prod.fst := by
  refine (map_eq_of_expect fun φ => ?_).symm
  rw [Fintype.sum_prod_type]; simp [ProbDist.fst, Finset.sum_mul]

lemma snd_eq_map (P : ProbDist (α × β)) : P.snd = P.map Prod.snd := by
  refine (map_eq_of_expect fun φ => ?_).symm
  rw [Fintype.sum_prod_type_right]; simp [ProbDist.snd, Finset.sum_mul]

/-- Joint law of `(A, B)` with `A ~ Q` and `B ~ K A`. -/
noncomputable def kprod (Q : ProbDist α) (K : α → ProbDist β) : ProbDist (α × β) where
  pmf := fun t => Q.pmf t.1 * (K t.1).pmf t.2
  nonneg := fun t => mul_nonneg (Q.nonneg _) ((K _).nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, (K _).sum_one, mul_one, Q.sum_one]

/-- Chain rule for a kernel: `H(A, B) = H(A) + ∑ Q(a) H(K a)`. -/
theorem shannonEntropy_kprod (Q : ProbDist α) (K : α → ProbDist β) :
    shannonEntropy (kprod Q K) = shannonEntropy Q + ∑ a, Q.pmf a * shannonEntropy (K a) := by
  have hl := log_two_pos.ne'
  have h : ∀ a, ∑ b, Real.negMulLog (Q.pmf a * (K a).pmf b)
      = Real.negMulLog (Q.pmf a) + Q.pmf a * ∑ b, Real.negMulLog ((K a).pmf b) := by
    intro a
    simp_rw [Real.negMulLog_mul]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, (K a).sum_one, one_mul, ← Finset.mul_sum]
  simp only [shannonEntropy_eq_sum_negMulLog, kprod]
  rw [Fintype.sum_prod_type]
  simp only [h]
  rw [Finset.sum_add_distrib, add_div]
  congr 1
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun a _ => by ring

end Calculus

section Core

variable {G U V : Type*} [Fintype G] [Fintype U] [Fintype V]

/-- Joint law of `((X, Y), (U, V))` under `U - X - Y - V`. -/
noncomputable def coreJoint (p : ProbDist (G × G)) (L : G → ProbDist U) (M : G → ProbDist V) :
    ProbDist ((G × G) × (U × V)) :=
  kprod p (fun xy => (L xy.1).prod (M xy.2))

/-- The unnormalized Ahlswede–Han sum rate `I(XY; UV) + 2 H(Z | UV)`, `Z = op X Y`. -/
noncomputable def ahObj (op : G → G → G) (p : ProbDist (G × G)) (L : G → ProbDist U)
    (M : G → ProbDist V) : ℝ :=
  mutualInfo (coreJoint p L M) +
    2 * condEntropy ((coreJoint p L M).map (fun t => (op t.1.1 t.1.2, t.2)))

end Core

/-! ### The binary source, its Fourier coordinates, and the `m`-letter Ahlswede–Han rate -/

/-- `(-1)^b`. -/
def sgn (b : Bool) : ℝ := if b then -1 else 1

/-- `μ_X = E (-1)^X`. -/
noncomputable def muX (P : ProbDist (Bool × Bool)) : ℝ := ∑ s, P.pmf s * sgn s.1
/-- `μ_Y = E (-1)^Y`. -/
noncomputable def muY (P : ProbDist (Bool × Bool)) : ℝ := ∑ s, P.pmf s * sgn s.2
/-- `ρ = E (-1)^(X ⊕ Y)`. -/
noncomputable def rhoZ (P : ProbDist (Bool × Bool)) : ℝ := ∑ s, P.pmf s * sgn (xor s.1 s.2)

/-- `H(X ⊕ Y)` in bits. -/
noncomputable def entZ (P : ProbDist (Bool × Bool)) : ℝ :=
  shannonEntropy (P.map (fun s => xor s.1 s.2))

/-- Law of `(X^m, Y^m)`, `m` independent copies of `(X, Y) ~ P`. -/
noncomputable def wordLaw (P : ProbDist (Bool × Bool)) (m : ℕ) :
    ProbDist ((Fin m → Bool) × (Fin m → Bool)) :=
  (iidDist P m).map (fun s => (fun i => (s i).1, fun i => (s i).2))

/-- Componentwise modulo-two sum of words. -/
def xorWord {m : ℕ} (x y : Fin m → Bool) : Fin m → Bool := fun i => xor (x i) (y i)

/-- The `m`-letter Ahlswede–Han sum rate `(1/m) [I(X^m Y^m; U V) + 2 H(Z^m | U V)]` of the
stochastic descriptions `U ~ L(X^m)`, `V ~ M(Y^m)`. -/
noncomputable def ahRate (P : ProbDist (Bool × Bool)) {m : ℕ} {U V : Type*} [Fintype U] [Fintype V]
    (L : (Fin m → Bool) → ProbDist U) (M : (Fin m → Bool) → ProbDist V) : ℝ :=
  ahObj xorWord (wordLaw P m) L M / m

lemma sum_bool_prod (f : Bool × Bool → ℝ) :
    ∑ s, f s = f (false, false) + f (false, true) + f (true, false) + f (true, true) := by
  rw [Fintype.sum_prod_type]; simp; ring

/-- Fourier inversion: the cell probabilities in terms of `(μ_X, μ_Y, ρ)`. -/
theorem pmf_fourier (P : ProbDist (Bool × Bool)) (x y : Bool) :
    P.pmf (x, y) = (1 + muX P * sgn x + muY P * sgn y + rhoZ P * sgn (xor x y)) / 4 := by
  have h := P.sum_one
  rw [sum_bool_prod] at h
  unfold muX muY rhoZ
  rw [sum_bool_prod, sum_bool_prod, sum_bool_prod]
  cases x <;> cases y <;> simp [sgn] <;> linarith

/-- `P` is doubly symmetric iff `μ_X = μ_Y = 0`. -/
theorem doublySymmetric_iff (P : ProbDist (Bool × Bool)) :
    (P.pmf (false, false) = P.pmf (true, true) ∧ P.pmf (false, true) = P.pmf (true, false)) ↔
      muX P = 0 ∧ muY P = 0 := by
  simp only [pmf_fourier P, sgn]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> simp at h1 h2 <;> linarith
  · rintro ⟨h1, h2⟩; simp [h1, h2]

/-- The Csiszár–Körner condition for Slepian–Wolf optimality in Fourier coordinates. -/
theorem csiszarKorner_iff (P : ProbDist (Bool × Bool)) :
    (0 ≤ (P.pmf (false, false) - P.pmf (true, false)) * (P.pmf (false, true) - P.pmf (true, true)) ∨
      0 ≤ (P.pmf (false, false) - P.pmf (false, true)) *
        (P.pmf (true, false) - P.pmf (true, true))) ↔
      |rhoZ P| ≤ |muX P| ∨ |rhoZ P| ≤ |muY P| := by
  simp only [pmf_fourier P, sgn, ← sq_le_sq]
  simp
  constructor
  · rintro (h | h)
    · left; nlinarith
    · right; nlinarith
  · rintro (h | h)
    · left; nlinarith
    · right; nlinarith

end InfoTheory.PaperProofs.KornerMartonModuloSum
