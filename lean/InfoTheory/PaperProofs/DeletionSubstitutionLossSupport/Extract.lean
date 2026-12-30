import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Observe

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss
open InfoTheory InfoTheory.Bridge

variable {ρ q r : ℝ} {m n : ℕ}

def count (u : Word n) := (survivors (fun _ => false) u).length

theorem length_survivors (x u : Word n) : (survivors x u).length = count u := by
  unfold count survivors
  induction List.finRange n with
  | nil => rfl
  | cons a l ih =>
    cases h : u a <;> simp [h,ih]

def extract (u x : Word n) : Word (count u) :=
  fun i => (survivors x u).get (Fin.cast (length_survivors x u).symm i)

theorem ofFn_extract (u x : Word n) : List.ofFn (extract u x) = survivors x u := by
  have aux (l : List Bool) (k : ℕ) (h : l.length = k) :
      List.ofFn (fun i => l.get (Fin.cast h.symm i)) = l := by
    subst k
    exact List.ofFn_get _
  exact aux _ _ (length_survivors x u)

theorem ofFn_append (x : Word m) (y : Word n) :
    List.ofFn (Fin.append x y) = List.ofFn x ++ List.ofFn y := by
  rw [List.ofFn_add]
  simp

theorem mask_expectation {p : ℝ} (hp : p ∈ Interior) (g : Word (n+1) → ℝ) :
    ∑ u, (masks hp (n+1)).pmf u * g u =
      ∑ v, (masks hp n).pmf v * ((1-p)*g (Fin.append v (bit false)) +
        p*g (Fin.append v (bit true))) := by
  rw [word_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [sum_bit,append_masks,append_masks]
  have h0 : (masks hp 1).pmf (bit false) = 1-p := by
    simp [masks,iidDist,ProbDist.bernoulli,bit]
  have h1 : (masks hp 1).pmf (bit true) = p := by
    simp [masks,iidDist,ProbDist.bernoulli,bit]
  rw [h0,h1]
  ring

theorem count_append (u : Word m) (v : Word n) :
    count (Fin.append u v) = count u + count v := by
  rw [← length_survivors (Fin.append (fun _ => false) (fun _ => false)) (Fin.append u v),
    survivors_append, List.length_append]
  rfl

theorem count_mean {p : ℝ} (hp : p ∈ Interior) (n : ℕ) :
    ∑ u, (masks hp n).pmf u * count u = (n:ℝ)*p := by
  induction n with
  | zero =>
    have h0 (u : Word 0) : count u = 0 := by simp [count,survivors]
    simp [h0]
  | succ n ih =>
    rw [mask_expectation]
    have h0 : count (bit false) = 0 := rfl
    have h1 : count (bit true) = 1 := rfl
    simp only [count_append,h0,h1,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
    calc
      _ = ∑ u, ((masks hp n).pmf u * count u + (masks hp n).pmf u * p) := by
        apply Finset.sum_congr rfl
        intro u _
        ring
      _ = _ := by rw [Finset.sum_add_distrib,ih,← Finset.sum_mul,ProbDist.sum_one]; ring

run_cmd do
  for result in #[``length_survivors, ``ofFn_extract, ``ofFn_append, ``mask_expectation,
      ``count_append, ``count_mean] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss
