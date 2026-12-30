import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.GapWitnessScore

/-! Uniform witnesses for both private layers of the singleton/pair perturbation. -/
noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Gap
open Bridge Shearer
open scoped Classical
variable {X Y Z A B : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype B] {q : ℕ}

theorem residual_independent [Nonempty X] (P : ProbDist (X × X)) (h : P = ProbDist.uniform) :
    let l := log2 (Fintype.card X)
    given P Prod.fst Prod.snd = l ∧ given P Prod.snd Prod.fst = l ∧
    given P id Prod.fst = l ∧ given P id Prod.snd = l := by
  subst P
  let Q : ProbDist (X × X) := ProbDist.uniform
  let l := log2 (Fintype.card X)
  have a : H Q Prod.fst ≤ l := shannonEntropy_le_log2_card _
  have b : H Q Prod.snd ≤ l := shannonEntropy_le_log2_card _
  have c : H Q id ≤ H Q Prod.fst + H Q Prod.snd :=
    H_add Q (fun _ _ e f => Prod.ext e f)
  have d : H Q id = 2 * l := H_both Function.injective_id
  have e : H Q (pair Prod.fst Prod.snd) = 2 * l := d
  have f : H Q (pair Prod.snd Prod.fst) = 2 * l :=
    H_both (fun _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
  have j : ∀ g : X × X → X, H Q (pair id g) = 2 * l := by
    intro g
    rw [← d]
    apply H_eq
    intro i k
    exact ⟨fun h => congrArg Prod.fst h,fun h => congrArg _ h⟩
  change given Q Prod.fst Prod.snd = l ∧ given Q Prod.snd Prod.fst = l ∧
    given Q id Prod.fst = l ∧ given Q id Prod.snd = l
  simp only [given,e,f,j]
  constructor
  · linarith
  all_goals repeat' first | constructor | linarith

theorem residual_formula (hq : 2 ≤ q) (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (P : ProbDist (Letter q)) (h : ∀ x, P.pmf x = 1 / Fintype.card (Letter q)) :
    let W := eve hq r hr
    let R := (1-r)/2 * log2 q + r/12
    residual P W id = 2 * R ∧
    residual P W Prod.fst = residual P W Prod.snd ∧
    R ≤ residual P W Prod.fst ∧
    (r = 0 → residual P W Prod.fst = R) := by
  haveI : NeZero q := ⟨by omega⟩
  have hp : P = ProbDist.uniform := dist_ext h
  obtain ⟨a,b,c,d⟩ := residual_independent P hp
  have e : given P Prod.fst Prod.fst = 0 := given_zero _ _ _ (fun _ _ e => e)
  have f : given P Prod.snd Prod.snd = 0 := given_zero _ _ _ (fun _ _ e => e)
  have j : ∀ {T : Type} [Fintype T] (m : Letter q → T), given P m id = 0 :=
    fun m => given_zero P m _ (fun _ _ e => congrArg m e)
  dsimp only
  simp only [eve,residual_tags,residual_reveal,a,b,c,d,e,f,j,Fintype.card_fin]
  rw [hp, pair_entropy, ← pair_symmetry]
  have k := pair_half (q := q) (size hq)
  refine ⟨by ring,by ring,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left k hr.1]
  · intro he; rw [he]; ring

theorem uniformPrefix (hq : 2 ≤ q) (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    ∃ P Q : ProbDist (Fin q × Letter q),
      (1-r)/2 * log2 q + r/12 ≤ prefixScore (reveal Prod.fst) (eve hq r hr) P ∧
      (1-r)/2 * log2 q + r/12 ≤ prefixScore (reveal Prod.snd) (eve hq r hr) Q := by
  haveI : NeZero q := ⟨by omega⟩
  let P : ProbDist (Letter q) := ProbDist.uniform
  obtain ⟨_,a,b,_⟩ := residual_formula hq r hr P (fun _ => rfl)
  refine ⟨witnessLaw P Prod.fst,witnessLaw P Prod.snd,?_⟩
  rw [prefix_witness,prefix_witness,← a]
  exact ⟨b,b⟩

theorem uniform_score (P : ProbDist (X × X)) (W : DMC (X × X) Y) :
    CEGScore (reveal Prod.fst) (reveal Prod.snd) W (identityAux P) =
      min (residual P W Prod.fst) (residual P W Prod.snd) ∧
    YAGScore (reveal Prod.fst) (reveal Prod.snd) W (identityAux P) =
      min (min (residual P W Prod.fst) (residual P W Prod.snd)) (residual P W id / 2) := by
  have u : given P Prod.fst Prod.fst = 0 := given_zero _ _ _ (fun _ _ e => e)
  have v : given P Prod.snd Prod.snd = 0 := given_zero _ _ _ (fun _ _ e => e)
  simp only [YAGScore,CEGScore,identity_info₁,identity_info₂,identity_penalty,residual_reveal,
    and_self,u,v,sub_zero,sub_sub_cancel]

theorem uniformYAG (hq : 2 ≤ q) (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    (1-r)/2 * log2 q + r/12 ≤ YAG (reveal Prod.fst) (reveal Prod.snd) (eve hq r hr) := by
  haveI : NeZero q := ⟨by omega⟩
  let P : ProbDist (Letter q) := ProbDist.uniform
  obtain ⟨a,b,c,_⟩ := residual_formula hq r hr P (fun _ => rfl)
  refine le_trans ?_ (score_le_YAG _ _ _ (identityAux P))
  rw [(uniform_score P _).2,a,← b,min_self]
  exact le_min c (by linarith)

theorem uniformCEG (hq : 2 ≤ q) (hr : 0 ∈ Set.Icc (0:ℝ) 1) :
    1/2 * log2 q ≤ CEG (reveal Prod.fst) (reveal Prod.snd) (eve hq 0 hr) := by
  haveI : NeZero q := ⟨by omega⟩
  let P : ProbDist (Letter q) := ProbDist.uniform
  obtain ⟨a,b,_,c⟩ := residual_formula hq 0 hr P (fun _ => rfl)
  unfold CEG
  refine le_csSup ⟨log2 (Fintype.card (Fin q)), ?_⟩ ⟨identityAux P,?_,?_⟩
  · rintro r ⟨p,_,rfl⟩
    refine (min_le_left _ _).trans ?_
    exact (sub_le_self _ (condMutualInfo_nonneg _)).trans (info_bound _)
  · rw [identity_penalty,a,← b,c rfl]; ring
  · rw [(uniform_score P _).1,← b,min_self,c rfl]; ring

run_cmd do
  for result in #[``residual_independent, ``residual_formula, ``uniformPrefix, ``uniform_score, ``uniformYAG, ``uniformCEG] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Gap
