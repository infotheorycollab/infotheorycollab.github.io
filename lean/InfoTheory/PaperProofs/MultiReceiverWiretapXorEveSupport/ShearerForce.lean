import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.ShearerCondition

/-! The balanced inequality tolerates arbitrarily many positions at which the sum
is always revealed. We remove one such position and condition on both its inputs. -/
noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
open Bridge

variable {Ω A B C D G : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]
  [Fintype D] [Fintype G] {n : ℕ}

open scoped Classical

def productWeight (r : Fin n → StateLaw) : ProbDist (Word State n) where
  pmf s := ∏ i, (r i).pmf (s i)
  nonneg _ := Finset.prod_nonneg fun i _ => (r i).nonneg _
  sum_one := by rw [← Fintype.prod_sum]; simp [ProbDist.sum_one]

def forced : StateLaw where
  pmf a := if a = 3 then 1 else 0
  nonneg a := by split <;> norm_num
  sum_one := by simp

def ins (i : Fin (n+1)) (a : State) (s : Word State n) : Word State (n+1) :=
  Fin.insertNth (α := fun _ => State) i a s

theorem split_weight (r : Fin (n+1) → StateLaw) (i : Fin (n+1)) (F : Word State (n+1) → ℝ) :
    ∑ s, (productWeight r).pmf s * F s =
      ∑ a, (r i).pmf a * ∑ t, (productWeight (r ∘ i.succAbove)).pmf t * F (ins i a t) := by
  rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ => State) i), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  change (∏ j, (r j).pmf (ins i a t j)) * _ = _
  rw [Fin.prod_univ_succAbove _ i]
  simp [ins, productWeight, mul_assoc, Fin.insertNthEquiv]

variable [Nonempty G]

def Good (L : Latin G) (κ : ℝ) (r : Fin n → StateLaw) : Prop :=
  ∀ {Ω A C : Type} [Fintype Ω] [Fintype A] [Fintype C]
    (P : ProbDist Ω) (m : Ω → A) (x y : Ω → Word G n) (z : Ω → C),
    (∑ s, (productWeight r).pmf s * given P m (pair (obs L x y s) z)) ≤
      (∑ i, (r i).pmf 3) * log2 (Fintype.card G) +
        κ * (given P m (pair x z) + given P m (pair y z))

theorem reveal (P : ProbDist Ω) (m : Ω → A) (b : Ω → B) (g : Ω → G)
    (c : Ω → C) (h : ∀ i j, b i = b j → g i = g j → c i = c j) :
    given P m b ≤ log2 (Fintype.card G) + given P m c := by
  have t := given_le P m (y := pair b g) (z := c) fun i j e =>
    h i j (congrArg Prod.fst e) (congrArg Prod.snd e)
  have k : H P (pair m b) ≤ H P (pair m (pair b g)) := by
    apply H_le
    simp only [pair, Prod.mk.injEq]
    exact fun _ _ e => ⟨e.1, e.2.1⟩
  have l : H P (pair b g) ≤ H P b + H P g :=
    H_add P fun _ _ a b => Prod.ext a b
  have j : H P g ≤ log2 (Fintype.card G) := shannonEntropy_le_log2_card _
  unfold given at t ⊢
  linarith

theorem forced_step (L : Latin G) (κ : ℝ) (hk : 0 ≤ κ)
    (r : Fin (n+1) → StateLaw) (i : Fin (n+1)) (hi : r i = forced)
    (h : Good L κ (r ∘ i.succAbove)) : Good L κ r := by
  intro Ω A C _ _ _ P m x y z
  let x' := fun a => x a ∘ i.succAbove
  let y' := fun a => y a ∘ i.succAbove
  let z' := fun a => (x a i, y a i, z a)
  let R := productWeight (r ∘ i.succAbove)
  rw [split_weight r i, Fin.sum_univ_succAbove _ i, hi]
  simp only [forced, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, one_mul]
  have u : given P m (pair x' z') ≤ given P m (pair x z) := by
    apply given_le
    simp only [pair, z', Prod.mk.injEq, x', funext_iff, Function.comp_apply]
    exact fun _ _ e => ⟨(i.forall_iff_succAbove).mpr ⟨e.2.1,e.1⟩,e.2.2.2⟩
  have v : given P m (pair y' z') ≤ given P m (pair y z) := by
    apply given_le
    simp only [pair, z', Prod.mk.injEq, y', funext_iff, Function.comp_apply]
    exact fun _ _ e => ⟨(i.forall_iff_succAbove).mpr ⟨e.2.2.1,e.1⟩,e.2.2.2⟩
  have t : ∀ s : Word State n, given P m (pair (obs L x y (ins i 3 s)) z) ≤
      log2 (Fintype.card G) + given P m (pair (obs L x' y' s) z') := by
    intro s
    apply reveal P m _ (fun a => x a i)
    intro a b e f
    have d := congrArg Prod.fst e
    change obs L x y (ins i 3 s) a = obs L x y (ins i 3 s) b at d
    simp only [pair, z', Prod.mk.injEq]
    refine ⟨funext fun j => ?_, f, ?_, congrArg Prod.snd e⟩
    · simpa [obs, x', y', ins] using congrFun d (i.succAbove j)
    · apply (L.row (x b i)).injective
      simpa [obs, ins, view, f] using congrFun d i
  have q := Finset.sum_le_sum (s := Finset.univ) fun s _ =>
    mul_le_mul_of_nonneg_left (t s) (R.nonneg s)
  simp only [mul_add, Finset.sum_add_distrib, average_const] at q
  have b := h P m x' y' z'
  apply q.trans
  simp only [Function.comp_apply, ← show R = productWeight (r ∘ i.succAbove) from rfl] at b
  linarith only [b, mul_le_mul_of_nonneg_left (add_le_add u v) hk]

run_cmd do
  for result in #[``split_weight, ``reveal, ``forced_step] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
