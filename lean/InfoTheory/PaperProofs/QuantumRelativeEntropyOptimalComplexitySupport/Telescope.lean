module
public import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Hybrid
/-! Telescoping over independent finite laws on coordinates. -/
@[expose] public section
noncomputable section
open Finset Real Function
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Hybrid
open Lobatto
variable {μ ν : Law} {I : Type} [DecidableEq I] {δ : ℝ}

lemma law_linear (h : Atoms μ) (f g : ℝ → ℝ) (a b : ℝ) :
    μ (fun x => a*f x + b*g x) = a*μ f + b*μ g := by
  induction h with
  | point x hx => rfl
  | add h h' ih ih' => dsimp only; rw [ih,ih'];ring
  | scale c hc h ih => dsimp only; rw [ih];ring

lemma law_comm (h : Atoms μ) (h' : Atoms ν) (f : ℝ → ℝ → ℝ) :
    μ (fun x => ν (f x)) = ν (fun y => μ (fun x => f x y)) := by
  induction h with
  | point x hx => rfl
  | @add m n h h'₁ ih ih' =>
    dsimp only; rw [ih,ih']
    simpa using (law_linear h' (fun y => m (fun x => f x y)) (fun y => n (fun x => f x y)) 1 1).symm
  | @scale m a _ h ih =>
    dsimp only; rw [ih]
    simpa using (law_linear h' (fun y => m (fun x => f x y)) id a 0).symm

lemma law_distance (h : Atoms μ) (hμ : μ (fun _ => 1)=1) (f g : ℝ → ℝ)
    (hp : ∀ x ∈ Set.Icc (0:ℝ) 2, |f x-g x| ≤ δ) : |μ f-μ g| ≤ δ := by
  have he : μ (fun x => f x-g x)=μ f-μ g := by
    simpa [sub_eq_add_neg] using law_linear h f g 1 (-1)
  rw [← he]
  simpa [hμ] using law_abs h _ δ hp

def inRange (x : I → ℝ) := ∀ i, x i ∈ Set.Icc (0:ℝ) 2

lemma update_good {x : I → ℝ} (hx : inRange x) (i : I) {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 2) :
    inRange (update x i z) := by
  intro j
  by_cases e : j=i
  · simpa [e] using hz
  · simpa [e] using hx j

def independent (μ : Law) (f : (I → ℝ) → ℝ) : List I → (I → ℝ) → ℝ
  | [], x => f x
  | i::l, x => μ (fun z => independent μ f l (update x i z))

def control (μ ν : Law) (δ : ℝ) (f : (I → ℝ) → ℝ) :=
  ∀ x, inRange x → ∀ i, |μ (fun y => f (update x i y)) - ν (fun y => f (update x i y))| ≤ δ

lemma stable_control (h : Atoms μ) (h' : Atoms ν) (hμ : μ (fun _ => 1)=1) (hν : ν (fun _ => 1)=1)
    {f : (I → ℝ) → ℝ} (hf : control μ ν δ f) (hl : 0 ≤ δ) (l : List I) :
    control μ ν δ (independent ν f l) := by
  induction l with
  | nil => exact hf
  | cons j l ih =>
    intro x hx i
    simp only [independent]
    rw [law_comm h h' (fun y t => independent ν f l (update (update x i y) j t)),
      law_comm h' h' (fun y t => independent ν f l (update (update x i y) j t))]
    apply law_distance h' hν
    intro t ht
    by_cases e : i=j
    · subst j
      simp only [update_idem]
      have const (ρ : Law) (hρ : Atoms ρ) (hn : ρ (fun _ => 1)=1) (a : ℝ) :
          ρ (fun _ => a)=a := by
        simpa [hn] using law_linear hρ (fun _ => 1) id a 0
      rw [const μ h (by assumption),const ν h' hν,sub_self,abs_zero]
      exact hl
    simp_rw [update_comm e]
    exact ih _ (update_good hx j ht) i

theorem telescope (h : Atoms μ) (h' : Atoms ν) (hμ : μ (fun _ => 1)=1) (hν : ν (fun _ => 1)=1)
    {f : (I → ℝ) → ℝ} (hf : control μ ν δ f) (hl : 0 ≤ δ) (l : List I)
    (x : I → ℝ) (hx : inRange x) :
    |independent μ f l x - independent ν f l x| ≤ l.length * δ := by
  induction l generalizing x with
  | nil => simp [independent]
  | cons i l ih =>
    rw [independent,independent,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    refine (abs_sub_le _ (μ fun z => independent ν f l (update x i z)) _).trans (add_le_add ?_ ?_)
    · exact law_distance h hμ _ _ (fun z hz => ih _ (update_good hx i hz))
    exact stable_control h h' hμ hν hf hl l x hx i

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Hybrid
