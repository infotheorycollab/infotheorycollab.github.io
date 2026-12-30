import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Exterior
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Orientation

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real
open InfoTheory
variable {n m k : ℕ}

theorem contains_append (l : Word n) (w : Word m) (r : Word k) :
    containsWord (Fin.append (Fin.append l w) r) w n := by
  refine ⟨by omega,?_⟩
  intro i hi
  have he := Fin.append_left (Fin.append l w) r (Fin.natAdd n (⟨i,hi⟩ : Fin m))
  rw [Fin.append_right] at he
  simp only [bit,dif_pos (show n+i < n+m+k by omega),dif_pos hi]
  exact he

def size (p : Pair n) (m : ℕ) := count p.1 + m + count p.2

def whole (l r : Word n) (w : Word m) (p : Pair n) : Word (size p m) :=
  Fin.append (Fin.append (extract p.1 l) w) (extract p.2 r)

theorem size_orient (p : Pair n) (U : Finset (Fin n)) : size (orient p U) m = size p m := by
  have he := count_both (orient p U)
  rw [orient_doubles,orient_singles,← count_both] at he
  unfold size
  omega


def move (h : k = n) (x : Word k) : Word n := h ▸ x

theorem move_contains (h : k = n) (x : Word k) (w : Word m) (a : ℕ) :
    containsWord (move h x) w a ↔ containsWord x w a := by subst n; rfl

theorem move_cost {ρ : ℝ} (hr : ρ ∈ Interior) (h : k = n) (x : Word k)
    (s : ∀ t, ProbDist (Word t)) :
    cost (row hr (move h x)) (s n) = cost (row hr x) (s k) := by subst n; rfl

noncomputable def term {ρ : ℝ} (hr : ρ ∈ Interior) (l r : Word n) (w : Word m)
    (s : ∀ t, ProbDist (Word t)) (p : Pair n) := cost (row hr (whole l r w p)) (s (size p m))

theorem conditional_cost {ρ : ℝ} (hr : ρ ∈ Interior) (l r : Word n) (w : Word m)
    (s : ∀ t, ProbDist (Word t)) (hs : ∀ t y, 0 < (s t).pmf y)
    (p : Pair n) {j : ℕ} (hj : 2*(j:ℝ) ≤ √(((singles p).card:ℝ)+1))
    (hw : 1 ≤ (mismatch w j:ℝ)*ρ^2) :
    (1-exp (-1/2))/4 ≤
      (∑ U ∈ (singles p).powerset, term hr l r w s (orient p U)) / 2^(singles p).card := by
  have hx (U : Finset (Fin n)) (hu : U ⊆ singles p) :
      containsWord (move (size_orient p U) (whole l r w (orient p U))) w ((doubles p).card+U.card) := by
    have hc := count_left (orient p U)
    rw [orient_doubles,left_orient p hu] at hc
    rw [move_contains,← hc]
    exact contains_append _ w _
  have he := exterior_cost hr _ hj w hw _ hx _ (hs (size p m))
  simp only [move_cost] at he
  exact he

run_cmd do
  for result in #[``contains_append, ``size_orient, ``move_contains, ``move_cost, ``conditional_cost] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
