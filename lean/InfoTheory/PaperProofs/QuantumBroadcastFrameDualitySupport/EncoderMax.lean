import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Encoder
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.BinaryGram

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.Spectral
open Real Set Measured Assignment Increment Matrix TwoBasis
open scoped Classical ComplexOrder Matrix
variable {U V D : Type} [Fintype U] [Fintype V] [Fintype D] [DecidableEq D] [Nonempty V]

namespace Family
variable (A : Family U V D)

def scores := {r : ℝ | ∃ p ∈ stdSimplex ℝ U, ∃ k ∈ kernel U V,
  negS (A.flat.state (joint p k)) - energy p = r}

lemma pure_mem : A.achievable ⊆ A.scores := by
  rintro _ ⟨g,p,hp,rfl⟩
  exact ⟨p,hp,sectionLaw g,section_mem _,by rw [A.exact_state]; rfl⟩

theorem maximize {r : ℝ} (h : IsGreatest A.achievable r) : IsGreatest A.scores r := by
  refine ⟨A.pure_mem h.1,?_⟩
  rintro _ ⟨p,hp,k,hk,rfl⟩
  obtain ⟨g,hg⟩ := A.reduction hp hk
  exact hg.trans (h.2 ⟨g,p,hp,rfl⟩)

theorem maximum_scores [Nonempty U] : IsGreatest A.scores (sSup A.achievable) :=
  A.maximize A.maximum

/-- Pure output columns assembled according to a deterministic encoder. -/
def columns (v : U → V → D → ℂ) (f : U → V) : Matrix D U ℂ :=
  Matrix.of fun i u => v u (f u) i

def Pure (v : U → V → D → ℂ) : Prop :=
  ∀ u a i j, A.M u a i j = v u a i * star (v u a j)

lemma state_columns {v : U → V → D → ℂ} (hv : A.Pure v) (f : U → V)
    (p : U → ℝ) [DecidableEq U] :
    (A.choose f).state p = weighted (columns v f) p := by
  unfold Pure at hv
  ext i j
  rw [weighted,Matrix.mul_apply]
  simp [Ensemble.state,choose,Matrix.sum_apply,hv,Matrix.mul_diagonal,columns,mul_assoc,mul_comm,mul_left_comm]

lemma unit_columns {v : U → V → D → ℂ} (hv : A.Pure v) (f : U → V) (u : U) :
    ((columns v f)ᴴ * columns v f) u u = 1 := by
  unfold Pure at hv
  simpa [Matrix.trace,Matrix.diag,hv,Matrix.mul_apply,columns,mul_comm] using A.tr u (f u)

lemma coin_form {p : Fin 2 → ℝ} (h : p ∈ stdSimplex ℝ (Fin 2)) :
    p 0 ∈ Icc (0:ℝ) 1 ∧ p = coin (p 0) := by
  have ht := h.2
  rw [Fin.sum_univ_two] at ht
  refine ⟨⟨h.1 _,by linarith [h.1 1]⟩,?_⟩
  funext i
  fin_cases i
  · rfl
  · change p 1 = 1-p 0
    linarith

lemma coin_energy (p : ℝ) : energy (coin p) = -binEntropy p := by
  simp [energy,Fin.sum_univ_two,coin,phi,binEntropy,log_inv]
  <;> ring

variable (B : Family (Fin 2) V D)

def cross (v : Fin 2 → V → D → ℂ) (f : Fin 2 → V) : ℂ :=
  let H := (columns v f)ᴴ * columns v f
  H 0 1 * H 1 0

/-- Exact optimum over arbitrary stochastic encoders, including zero-probability rows. -/
theorem binary_max {v : Fin 2 → V → D → ℂ} (hv : B.Pure v) {μ : ℝ}
    (hm : μ ∈ Icc (0:ℝ) 1)
    (hu : ∀ f, ∃ c ∈ Icc (0:ℝ) μ, cross v f = (c:ℂ))
    (ha : ∃ f, cross v f = (μ:ℂ)) : IsGreatest B.scores (log 2 - g μ) := by
  apply B.maximize
  constructor
  · obtain ⟨f,hf⟩ := ha
    have hp : coin (1/2) ∈ stdSimplex ℝ (Fin 2) := by
      constructor
      · intro i
        fin_cases i <;> norm_num [coin]
      · norm_num [coin,Fin.sum_univ_two]
    refine ⟨f,_,hp,?_⟩
    rw [Ensemble.objective,B.state_columns hv,coin_energy,
      binary_entropy _ (B.unit_columns hv _) hf (by constructor <;> norm_num) hm,
      show 1-4*(1-μ)*(1/2:ℝ)*(1-1/2) = μ by ring,one_div,binEntropy_two_inv]
    ring
  · rintro _ ⟨f,p,hp,rfl⟩
    obtain ⟨c,hc,hf⟩ := hu f
    obtain ⟨h₀,he⟩ := coin_form hp
    rw [Ensemble.objective,B.state_columns hv,he,coin_energy,sub_neg_eq_add,add_comm]
    exact binary_upper _ (B.unit_columns hv _) hf h₀ hc hm.2

end Family

open Lean in
run_cmd do
  for n in #[``Family.maximum_scores, ``Family.binary_max] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.Spectral
end
