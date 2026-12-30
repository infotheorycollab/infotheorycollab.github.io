import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.ShearerExperiment
import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.ShearerProperties

/-! Single-letter information for the independent uniform scheme. -/
noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
open Bridge

variable {Ω A B C D G : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]
  [Fintype D] [Fintype G] {n : ℕ}

variable [Nonempty G]

def letter (L : Latin G) (s : State) (x : G × G) := view L s x.1 x.2

def eve (L : Latin G) (p : StateLaw) := viewChannel p (letter L)

theorem given_zero (P : ProbDist Ω) (m : Ω → A) (x : Ω → B)
    (h : ∀ i j, x i = x j → m i = m j) : given P m x = 0 := by
  apply sub_eq_zero.mpr
  apply H_eq
  simp only [pair, Prod.mk.injEq]
  exact fun i j => ⟨And.right,fun e => ⟨h i j e,e⟩⟩

theorem given_const (P : ProbDist Ω) (m : Ω → A) (x : Ω → B)
    (h : ∀ i j, x i = x j) : given P m x = H P m := by
  rw [← given_unit P m]
  exact given_congr P m (fun i j => ⟨fun _ => rfl,fun _ => h i j⟩)

theorem given_first (P : ProbDist Ω) (u : Ω → A) (m : Ω → B) (x : Ω → C)
    (h : ∀ i j, u i = u j) : given P (pair u m) x = given P m x := by
  unfold given
  congr 1
  apply H_eq
  simp only [pair,Prod.mk.injEq]
  exact fun i j => and_congr (and_iff_right (h i j)) Iff.rfl

theorem H_both {f : G × G → G × G} (hf : Function.Injective f) :
    H ProbDist.uniform f = 2 * log2 (Fintype.card G) := by
  rw [H, shannonEntropy_map_injective _ hf, Known.shannonEntropy_uniform, Fintype.card_prod,
    Nat.cast_mul, ← sq, log2, Real.log_pow, mul_div_assoc]
  norm_num [log2]

theorem pair_letters (L : Latin G) (s t : State) (hs : s ≠ 0) (ht : t ≠ 0) (h : s ≠ t) :
    H ProbDist.uniform (pair (letter L s) (letter L t)) = 2 * log2 (Fintype.card G) := by
  apply H_both
  rintro ⟨a,b⟩ ⟨c,d⟩ e
  fin_cases s <;> fin_cases t <;> try contradiction
  all_goals norm_num [pair,letter,view] at e ⊢
  all_goals
    rcases e with ⟨e,f⟩
    first
    | exact ⟨e,f⟩
    | exact ⟨f,e⟩
    | subst c; exact ⟨rfl,(L.row a).injective (by assumption)⟩
    | subst d; exact ⟨(L.col b).injective (by assumption),rfl⟩

theorem one_letter (L : Latin G) (s : State) (hs : s ≠ 0) :
    H ProbDist.uniform (letter L s) = log2 (Fintype.card G) := by
  let t : State := if s = 1 then 2 else 1
  have ht : t ≠ 0 := by unfold t; split <;> decide
  have e : s ≠ t := by unfold t; split; subst s; decide; assumption
  have a : H ProbDist.uniform (pair (letter L s) (letter L t)) ≤
      H ProbDist.uniform (letter L s) + H ProbDist.uniform (letter L t) :=
    H_add _ fun _ _ h k => Prod.ext h k
  rw [pair_letters L s t hs ht e] at a
  have b : ∀ i, H ProbDist.uniform (letter L i) ≤ log2 (Fintype.card G) :=
    fun _ => shannonEntropy_le_log2_card _
  linarith [b s, b t]

theorem uniform_given (L : Latin G) (s t : State) (hs : s ≠ 0) :
    given ProbDist.uniform (letter L s) (letter L t) =
    if t = s then 0 else log2 (Fintype.card G) := by
  split
  next e => subst t; exact given_zero _ _ _ (fun _ _ h => h)
  next h =>
    by_cases ht : t = 0
    · subst t
      rw [given_const _ _ _ (fun _ _ => rfl), one_letter L s hs]
    · rw [given, pair_letters L s t hs ht (Ne.symm h), one_letter L t ht]
      ring

theorem uniform_pair_given (L : Latin G) (s : State) :
    given ProbDist.uniform (pair (letter L 1) (letter L 2)) (letter L s) =
    if s = 0 then 2 * log2 (Fintype.card G) else log2 (Fintype.card G) := by
  split
  next e =>
    subst s
    rw [given_const _ _ _ (fun _ _ => rfl), pair_letters L 1 2 (by decide) (by decide) (by decide)]
  next h =>
    have b : H ProbDist.uniform (pair (pair (letter L 1) (letter L 2)) (letter L s)) =
        H ProbDist.uniform (pair (letter L 1) (letter L 2)) := by
      apply H_eq
      intro i j
      change ((i, letter L s i) = (j, letter L s j)) ↔ i = j
      simp
      exact fun e => congrArg _ e
    rw [given,b,pair_letters L 1 2 (by decide) (by decide) (by decide),one_letter L s h]
    ring

def singleScore (P : ProbDist Ω) (m : Ω → A) (x : Ω → G × G)
    (L : Latin G) (p : StateLaw) (i : State) :=
  (∑ s, p.pmf s * given P m (letter L s ∘ x)) - given P m (letter L i ∘ x)

def single (L : Latin G) (p : StateLaw) (i : State) :=
  sSup {r | ∃ (Ω A : Type) (f : Fintype Ω) (g : Fintype A)
    (P : ProbDist Ω) (m : Ω → A) (x : Ω → G × G), r = singleScore P m x L p i}

theorem single_bound (P : ProbDist Ω) (m : Ω → A) (x : Ω → G × G) (L : Latin G)
    (p : StateLaw) (i : State) :
    singleScore P m x L p i ≤ (1 - p.pmf i) * log2 (Fintype.card G) := by
  let d := given P m (letter L i ∘ x)
  let Q := log2 (Fintype.card G)
  have t : ∀ s, given P m (letter L s ∘ x) ≤ d + Q - (if i = s then Q else 0) := by
    intro s
    split
    next e => subst s; unfold d; linarith
    next =>
      rw [sub_zero]
      have a : H P m ≤ H P (pair m (letter L i ∘ x)) :=
        H_le P fun _ _ e => congrArg Prod.fst e
      have b : H P (letter L i ∘ x) ≤ Q := shannonEntropy_le_log2_card _
      have c := given_le P m (y := letter L s ∘ x) (z := fun _ => ()) fun _ _ _ => rfl
      rw [given_unit] at c
      unfold d given
      unfold given at c
      linarith
  have h := Finset.sum_le_sum (s := Finset.univ) fun s _ => mul_le_mul_of_nonneg_left (t s) (p.nonneg s)
  simp only [mul_sub, Finset.sum_sub_distrib, average_const, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h
  unfold singleScore
  unfold d Q at h
  linarith

theorem independent_rate (L : Latin G) (p : StateLaw) (i : State) (hi : i ≠ 0) :
    (∑ s, p.pmf s * given ProbDist.uniform (letter L i) (letter L s)) =
      (1 - p.pmf i) * log2 (Fintype.card G) := by
  let Q := log2 (Fintype.card G)
  have e : ∀ s, given ProbDist.uniform (letter L i) (letter L s) =
      Q - (if s = i then Q else 0) := by
    intro s
    rw [uniform_given L i s hi]
    unfold Q
    split <;> ring
  simp only [e, mul_sub, Finset.sum_sub_distrib, average_const, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  unfold Q
  ring

theorem single_capacity (L : Latin G) (p : StateLaw) (i : State) (hi : i ≠ 0) :
    single L p i = (1 - p.pmf i) * log2 (Fintype.card G) := by
  unfold single
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨G × G, G, inferInstance, inferInstance, ProbDist.uniform, letter L i, id, ?_⟩
    simp only [singleScore, Function.comp_id, independent_rate L p i hi,
      given_zero _ (letter L i) (letter L i) (fun _ _ h => h), sub_zero]
  · rintro r ⟨Ω,A,_,_,P,m,x,rfl⟩
    exact single_bound P m x L p i

run_cmd do
  for result in #[``given_zero, ``given_const, ``given_first, ``H_both, ``pair_letters, ``one_letter, ``uniform_given, ``uniform_pair_given, ``single_bound, ``independent_rate, ``single_capacity] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
