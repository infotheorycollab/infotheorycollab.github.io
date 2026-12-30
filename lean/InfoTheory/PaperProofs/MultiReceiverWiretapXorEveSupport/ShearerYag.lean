import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.ShearerSingle

/-! Explicit YAG auxiliary laws for both branches of the lower bound. -/
noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
open Bridge

variable {Ω A B C D G : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]
  [Fintype D] [Fintype G] {n : ℕ}

variable [Nonempty G]

def Y (L : Latin G) (p : StateLaw) :=
  YAG (detChannel (@Prod.fst G G)) (detChannel Prod.snd) (eve L p)

def cost (P : ProbDist Ω) (u : Ω → C) (a : Ω → A) (b : Ω → B)
    (x : Ω → G × G) (L : Latin G) (p : StateLaw) :=
  ∑ s, p.pmf s * (given P a (pair u (letter L s ∘ x)) + given P b (pair u (letter L s ∘ x))
     - given P (pair a b) (pair u (letter L s ∘ x)))

theorem Y_lower (P : ProbDist Ω) (u : Ω → C) (a : Ω → A) (b : Ω → B)
    (x : Ω → G × G) (L : Latin G) (p : StateLaw) :
    let d₁ := singleScore P (pair u a) x L p 1
    let d₂ := singleScore P (pair u b) x L p 2
    min (min d₁ d₂) ((d₁ + d₂ - cost P u a b x L p)/2) ≤ Y L p := by
  have t := score_le_YAG (detChannel (@Prod.fst G G)) (detChannel Prod.snd)
    (viewChannel p (letter L)) (simpleAux P u a b x)
  rw [YAGScore, CEGScore, det_info₁, det_info₂, view_info₁, view_info₂, view_penalty] at t
  simp only [sub_sub_sub_cancel_left] at t
  exact t

theorem independent_lower (L : Latin G) (p : StateLaw) :
    min (min (1 - p.pmf 1) (1 - p.pmf 2)) ((1 + p.pmf 0) / 2) *
      log2 (Fintype.card G) ≤ Y L p := by
  let P : ProbDist (G × G) := ProbDist.uniform
  let u : G × G → Unit := fun _ => ()
  let Q := log2 (Fintype.card G)
  have h : ∀ i : State, i ≠ 0 →
      singleScore P (pair u (letter L i)) id L p i = (1 - p.pmf i) * Q := by
    intro i hi
    simp only [singleScore, Function.comp_id, given_first P u _ _ (fun _ _ => rfl),
      given_zero P (letter L i) (letter L i) (fun _ _ e => e), sub_zero]
    exact independent_rate L p i hi
  have a : ∀ {T : Type} [Fintype T] (m : G × G → T) (s : State),
      given P m (pair u (letter L s ∘ id)) = given P m (letter L s) := by
    intro T _ m s
    apply given_congr
    simp [pair,u]
  have c : cost P u (letter L 1) (letter L 2) id L p = p.pmf 3 * Q := by
    unfold cost Q
    simp only [a]
    unfold P
    rw [Fin.sum_univ_four]
    simp only [uniform_given L 1 _ (by decide), uniform_given L 2 _ (by decide), uniform_pair_given]
    norm_num <;> ring_nf <;> simp
  have t := Y_lower P u (letter L 1) (letter L 2) id L p
  dsimp only at t
  rw [h 1 (by decide), h 2 (by decide), c] at t
  have q : 0 ≤ Q := by
    rw [show Q = H ProbDist.uniform (letter L 1) from (one_letter L 1 (by decide)).symm]
    exact shannonEntropy_nonneg _
  rw [show log2 (Fintype.card G) = Q from rfl, min_mul_of_nonneg _ _ q,
    min_mul_of_nonneg _ _ q]
  refine le_trans (min_le_min le_rfl ?_) t
  linarith only [congrArg (fun v => v * Q) (weights p)]

theorem common_lower (L : Latin G) (p : StateLaw) :
    (1 - p.pmf 1 - p.pmf 2) * log2 (Fintype.card G) ≤ Y L p := by
  let c := Classical.arbitrary G
  let x := fun i => (i, mate L c i)
  let u : G → Unit := fun _ => ()
  let P : ProbDist G := ProbDist.uniform
  let Q := log2 (Fintype.card G)
  let m := pair (@id G) u
  have a : H P m = Q := by
    have hi : Function.Injective m := fun _ _ e => congrArg Prod.fst e
    exact (shannonEntropy_map_injective _ hi).trans Known.shannonEntropy_uniform
  have b : given P m (letter L 1 ∘ x) = 0 :=
    given_zero P m _ (fun _ _ e => congrArg m e)
  have d : given P m (letter L 2 ∘ x) = 0 :=
    given_zero P m _ (fun _ _ e => congrArg m (mate_injective L c e))
  have g : given P m (letter L 0 ∘ x) = Q :=
    (given_const P m _ (fun _ _ => rfl)).trans a
  have j : given P m (letter L 3 ∘ x) = Q :=
    (given_const P m _ (by simp [letter,view,x,mate_spec])).trans a
  have f : (∑ s, p.pmf s * given P m (letter L s ∘ x)) = (1 - p.pmf 1 - p.pmf 2) * Q := by
    rw [Fin.sum_univ_four, b, d, g, j]
    linarith only [congrArg (fun v => v * Q) (weights p)]
  have k : cost P id u u x L p = 0 := by
    apply Finset.sum_eq_zero
    intro s _
    rw [given_zero _ u _ (fun _ _ _ => rfl), given_zero _ (pair u u) _ (fun _ _ _ => rfl)]
    ring
  have t := Y_lower P id u u x L p
  dsimp only at t
  unfold singleScore at t
  unfold m at b d f
  rw [k,f,b,d,sub_zero,min_self,sub_zero,show ∀ a : ℝ, (a+a)/2 = a by intro a; ring,min_self] at t
  exact t

theorem YAG_lower (L : Latin G) (p : StateLaw) :
    max (1 - p.pmf 1 - p.pmf 2)
      (min (min (1 - p.pmf 1) (1 - p.pmf 2)) ((1 + p.pmf 0) / 2)) *
      log2 (Fintype.card G) ≤ Y L p := by
  rcases max_choice (1 - p.pmf 1 - p.pmf 2)
      (min (min (1 - p.pmf 1) (1 - p.pmf 2)) ((1 + p.pmf 0) / 2)) with e|e <;> rw [e]
  · exact common_lower L p
  · exact independent_lower L p

run_cmd do
  for result in #[``Y_lower, ``independent_lower, ``common_lower, ``YAG_lower] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
