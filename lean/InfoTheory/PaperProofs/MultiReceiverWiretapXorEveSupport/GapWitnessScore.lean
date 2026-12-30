import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.GapWitnessPair
import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.GapChain

/-! Conditional entropies of the observed projections compute all three score terms. -/
noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Gap
open Bridge Shearer
open scoped Classical
variable {X Y Z A B : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype B] {q : ℕ}

theorem residual_obs (P : ProbDist X) (W : DMC X Y) (f : X → A) :
    residual P W f = obs P id W f - obs P id W (fun _ => ()) := by
  have h : H (W.joint P) (pair (f ∘ Prod.fst) Prod.snd) =
      H (W.joint P) (fun w => (w.2,f w.1)) := by
    apply H_eq
    simp [pair,and_comm]
  have g : H (W.joint P) Prod.snd = H (W.joint P) (fun w => (w.2,())) := by
    apply H_eq
    simp
  rw [residual,given,h,g]
  rfl

theorem residual_tags (P : ProbDist X) (W : DMC X Y) (V : DMC X Z) (f : X → A)
    (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    residual P (tags r hr W V) f = (1-r) * residual P W f + r * residual P V f := by
  simp only [residual_obs,obs_tags]
  ring

theorem residual_reveal (P : ProbDist X) (f : X → A) (g : X → B) :
    residual P (reveal g) f = given P f g := by
  rw [residual_obs,obs_reveal,obs_reveal,Function.comp_id,given]
  congr 1
  · apply H_eq; simp [pair,and_comm]
  · apply H_eq; simp [pair]

def witnessLaw (P : ProbDist X) (f : X → A) := P.map (pair f id)

theorem pass_witness (P : ProbDist X) (W : DMC X Y) (f : X → A) :
    pass W (witnessLaw P f) = (W.joint P).map fun w => (f w.1,w.2) := by
  apply dist_ext
  rintro ⟨a,y⟩
  simp only [pass,witnessLaw,ProbDist.map,DMC.joint,pair,id_eq,Prod.mk.injEq,
    Fintype.sum_prod_type,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases e : f x = a <;> simp [e,ite_mul]

theorem pass_info (P : ProbDist X) (W : DMC X Y) (f : X → A) :
    mutualInfo (pass W (witnessLaw P f)) = H P f - residual P W f := by
  rw [pass_witness, mutualInfo, ← Continuity.map_left, ← Continuity.map_right,
    map_comp_eq,map_comp_eq]
  simp only [Function.comp_def, Continuity.joint_input]
  change H P f + H (W.joint P) Prod.snd - H (W.joint P) (pair (f ∘ Prod.fst) Prod.snd) = _
  unfold residual given
  ring

theorem prefix_witness (P : ProbDist X) (W : DMC X Y) (f : X → A) :
    prefixScore (reveal f) W (witnessLaw P f) = residual P W f := by
  rw [prefixScore,pass_info,pass_info,residual_reveal,given_zero _ _ _ (fun _ _ e => e)]
  ring

def identityAux (P : ProbDist (X × X)) : Aux (X × X) :=
  simpleAux P (fun _ => ()) Prod.fst Prod.snd id

theorem identity_joint (P : ProbDist (X × X)) (W : DMC (X × X) Y) :
    (identityAux P).joint W =
      (W.joint P).map fun w => (((),(),w.1.1,w.1.2,w.1),w.2) := by
  apply dist_ext
  rintro ⟨d,z⟩
  let f := fun t : X × X => ((),(),t.1,t.2,t)
  change (P.map f).pmf d * W.trans d.2.2.2.2 z =
    ((W.joint P).map fun w => (f w.1,w.2)).pmf (d,z)
  simp only [ProbDist.map,DMC.joint,Finset.sum_mul]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  by_cases e : f x = d
  · subst d
    rw [Finset.sum_eq_single z]
    · simp [f]
    · intro y _ hy
      split
      next h => exact (hy (congrArg Prod.snd h)).elim
      next => rfl
    · simp
  · rw [if_neg e,zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro y _
    split
    next h => exact (e (congrArg Prod.fst h)).elim
    next => rfl

theorem identity_gain (P : ProbDist (X × X)) (W : DMC (X × X) Y) (f : X × X → A) :
    condMutualInfo ((W.joint P).map fun w => (((),f w.1),w.2,())) =
      H P f - residual P W f := by
  let J := W.joint P
  let k := f ∘ (@Prod.fst (X × X) Y)
  have h : H J (pair (fun _ => ()) k) = H J k := by apply H_eq; simp [pair]
  have g : H J k = H P f := by
    unfold H J k
    simp only [Function.comp_def,Continuity.joint_input]
  exact (cmi_const J (pair (fun _ => ()) k) Prod.snd).trans (by
    rw [h,g,given_first _ _ _ _ (fun _ _ => rfl)]
    rfl)

theorem identity_info₁ (P : ProbDist (X × X)) (W : DMC (X × X) Y) :
    info₁ W (identityAux P) = H P Prod.fst - residual P W Prod.fst := by
  erw [info₁,identity_joint,map_comp_eq]
  exact identity_gain P W Prod.fst

theorem identity_info₂ (P : ProbDist (X × X)) (W : DMC (X × X) Y) :
    info₂ W (identityAux P) = H P Prod.snd - residual P W Prod.snd := by
  erw [info₂,identity_joint,map_comp_eq]
  exact identity_gain P W Prod.snd

theorem identity_penalty (P : ProbDist (X × X)) (W : DMC (X × X) Y) :
    penalty W (identityAux P) =
      residual P W Prod.fst + residual P W Prod.snd - residual P W id := by
  erw [penalty,privateLaw,identity_joint,map_comp_eq]
  let J := W.joint P
  let z := fun w : (X × X) × Y => ((),(),w.2)
  let a := fun w : (X × X) × Y => w.1.1
  let b := fun w : (X × X) × Y => w.1.2
  have k : ∀ {T : Type} [Fintype T] (m : (X × X) × Y → T),
      given J m z = given J m Prod.snd := by
    intro T _ m
    apply given_congr
    simp [z]
  exact (cmi_rv J a b z).trans (by rw [k,k,k]; rfl)

run_cmd do
  for result in #[``residual_obs, ``residual_tags, ``residual_reveal, ``pass_witness, ``pass_info, ``prefix_witness, ``identity_joint, ``identity_gain, ``identity_info₁, ``identity_info₂, ``identity_penalty] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Gap
