import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.ShearerEntropy

/-! Eve's entropy for the four-state quasigroup channel. -/
noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
open Bridge

variable {Ω A B C D G : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]
  [Fintype D] [Fintype G] {n : ℕ}

structure Latin (G : Type) where
  op : G → G → G
  row : ∀ a, Function.Bijective (op a)
  col : ∀ b, Function.Bijective (fun a => op a b)

abbrev State := Fin 4
abbrev Word (G : Type) (n : ℕ) := Fin n → G
abbrev StateLaw := ProbDist State

def total (L : Latin G) (x y : Ω → Word G n) (w : Ω) (i : Fin n) :=
  L.op (x w i) (y w i)

theorem H_unit (P : ProbDist Ω) : H P (fun _ => ()) = 0 :=
  shannonEntropy_eq_zero_of_card_le_one _ (by simp)

theorem given_unit (P : ProbDist Ω) (x : Ω → A) : given P x (fun _ => ()) = H P x := by
  rw [given, H_unit, sub_zero]
  apply H_eq
  simp [pair]

theorem random_subset_unconditional (P : ProbDist Ω) (x : Ω → Word G n)
    (R : ProbDist B) (s : B → Finset (Fin n)) (a : ℝ)
    (h : ∀ i, a ≤ ∑ b, if i ∈ s b then R.pmf b else 0) :
    a * H P x ≤ ∑ b, R.pmf b * H P (pick x (s b)) := by
  simpa only [given_unit] using random_subset P x (fun _ => ()) R s a h

theorem H_add (P : ProbDist Ω) {x : Ω → A} {y : Ω → B} {u : Ω → C}
    (h : ∀ i j, x i = x j → y i = y j → u i = u j) :
    H P u ≤ H P x + H P y := by
  simpa only [H_unit, add_zero] using
    H_sub (z := fun _ => ()) P (fun _ _ _ => rfl) (fun _ _ _ => rfl) h

theorem cover (p : StateLaw) (r : State → Prop) [DecidablePred r] (i : Fin n) :
    (∑ s : Word State n, if i ∈ Finset.univ.filter (fun j => r (s j)) then
      (iidDist p n).pmf s else 0) = ∑ a, if r a then p.pmf a else 0 := by
  simpa [mul_ite] using iidDist_sum_coord p (fun a => if r a then 1 else 0) i

theorem weights (p : StateLaw) : p.pmf 0 + p.pmf 1 + p.pmf 2 + p.pmf 3 = 1 := by
  simpa [State, Fin.sum_univ_succ, add_assoc] using p.sum_one

variable [Nonempty G]

def view (L : Latin G) (s : State) (a b : G) : G :=
  if s = 1 then a else if s = 2 then b else if s = 3 then L.op a b else Classical.arbitrary G

def obs (L : Latin G) (x y : Ω → Word G n) (s : Word State n) (w : Ω) (i : Fin n) :=
  view L (s i) (x w i) (y w i)

def sumSet (s : Word State n) := Finset.univ.filter fun i => s i = 3
def directSet (s : Word State n) := Finset.univ.filter fun i => s i = 1 ∨ s i = 2

theorem obs_split (P : ProbDist Ω) (L : Latin G) (x y : Ω → Word G n) (s : Word State n) :
    H P (pick (total L x y) (sumSet s)) + given P (pick x (directSet s)) (total L x y)
      ≤ H P (obs L x y s) := by
  let w := total L x y
  have t : H P (pair (pick x (directSet s)) w) + H P (pick w (sumSet s)) ≤
      H P (obs L x y s) + H P w := by
    apply H_sub
    · intro i j e
      apply (pick_eq ..).mpr
      intro k hk
      have a : s k = 3 := (Finset.mem_filter.mp hk).2
      simpa [obs, view, a, w, total] using congrFun e k
    · intro i j e
      funext k
      exact congrFun e k
    · intro i j e f
      refine Prod.ext ((pick_eq ..).mpr ?_) f
      intro k hk
      rcases (Finset.mem_filter.mp hk).2 with a | a
      · simpa [obs, view, a] using congrFun e k
      · have b : y i k = y j k := by simpa [obs, view, a] using congrFun e k
        apply (L.col (y j k)).injective
        simpa [w, total, b] using congrFun f k
  unfold given
  unfold w at t
  linarith

theorem pair_total (P : ProbDist Ω) (L : Latin G) (x y : Ω → Word G n) :
    H P (pair x (total L x y)) = H P (pair x y) := by
  let w := total L x y
  have e : H P (pair x w) = H P (pair x y) := by
    apply H_eq
    intro i j
    simp only [pair, Prod.mk.injEq]
    constructor
    · rintro ⟨u,v⟩
      exact ⟨u, funext fun k => (L.row (x j k)).injective (by
        simpa [w, total, u] using congrFun v k)⟩
    · rintro ⟨u,v⟩
      exact ⟨u, by funext k; simp [w, total, u, v]⟩
  exact e

theorem entropy_lower (P : ProbDist Ω) (L : Latin G) (x y : Ω → Word G n) (p : StateLaw) :
    (p.pmf 1 + p.pmf 2) * H P (pair x y) +
      (p.pmf 3 - (p.pmf 1 + p.pmf 2)) * H P (total L x y) ≤
      ∑ s, (iidDist p n).pmf s * H P (obs L x y s) := by
  let w := total L x y
  have a := random_subset_unconditional P w (iidDist p n) sumSet (p.pmf 3) (by
    intro i
    unfold sumSet
    rw [cover p (fun z => z = 3)]
    simp)
  have b := random_subset P x w (iidDist p n) directSet (p.pmf 1 + p.pmf 2) (by
    intro i
    unfold directSet
    rw [cover p (fun z => z = 1 ∨ z = 2)]
    simp [State, Fin.sum_univ_succ])
  have e : H P (pair x w) = H P (pair x y) := pair_total P L x y
  apply le_trans _ (Finset.sum_le_sum (fun s _ =>
    mul_le_mul_of_nonneg_left (obs_split P L x y s) ((iidDist p n).nonneg s)))
  simp only [mul_add, Finset.sum_add_distrib]
  have g := add_le_add a b
  rw [given, e] at g
  unfold w at g
  linarith

run_cmd do
  for result in #[``H_unit, ``given_unit, ``random_subset_unconditional, ``H_add, ``cover, ``weights, ``obs_split, ``pair_total, ``entropy_lower] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
