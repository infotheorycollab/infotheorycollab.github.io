import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.ContinuityPrefix
import InfoTheory.Bridge.WiretapCoding
import InfoTheory.Bridge.WynerZiv
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Parallel
open InfoTheory.Bridge Continuity
variable {X Y Z M S : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype M] [Fintype S]

lemma ext {A B : DMC X Y} (h : ∀ x y, A.trans x y = B.trans x y) : A = B := by
  cases A; cases B; congr 1; exact funext fun x => funext (h x)

def tag (q : ProbDist S) (V : S → DMC X Y) : DMC X (S × Y) where
  trans x y := q.pmf y.1 * (V y.1).trans x y.2
  nonneg x y := mul_nonneg (q.nonneg _) ((V _).nonneg _ _)
  sum_one x := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, DMC.sum_one, mul_one, q.sum_one]

lemma comp_tag (T : DMC M X) (q : ProbDist S) (V : S → DMC X Y) :
    dmcComp T (tag q V) = tag q (fun s => dmcComp T (V s)) := by
  apply ext; intro m y
  simp only [dmcComp,tag,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma info_tag (P : ProbDist X) (q : ProbDist S) (V : S → DMC X Y) :
    mutualInfo ((tag q V).joint P) = ∑ s, q.pmf s * mutualInfo ((V s).joint P) := by
  have hs (s : S) (y : Y) : ((tag q V).joint P).snd.pmf (s,y) =
      q.pmf s * ((V s).joint P).snd.pmf y := by
    simp only [DMC.joint, ProbDist.snd, tag, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have hj (s : S) (x : X) (y : Y) : ((tag q V).joint P).pmf (x,s,y) =
      q.pmf s * ((V s).joint P).pmf (x,y) := mul_left_comm _ _ _
  simp only [mutualInfo_eq_klDivergence, dmc_joint_fst, klDivergence, Fintype.sum_prod_type,
    ProbDist.prod, hj, hs, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun y _ => ?_
  rcases (q.nonneg s).eq_or_lt with hz|hp
  · simp [← hz]
  rw [mul_left_comm (P.pmf x), mul_div_mul_left _ _ hp.ne']
  simp only [show ∀ a : ℝ, q.pmf s * a ≤ 0 ↔ a ≤ 0 from fun a => by simpa using (mul_le_mul_iff_right₀ hp (b := a) (c := 0))]
  split <;> simp [mul_assoc]

lemma transmit_joint (T : DMC M X) (W : DMC X Y) (P : ProbDist M) :
    transmitted W (T.joint P) = (dmcComp T W).joint P := by
  classical
  apply law_ext; rintro ⟨m,y⟩
  simp only [transmitted,ProbDist.map,DMC.joint,lift,dmcComp,Fintype.sum_prod_type,
    Prod.mk.injEq,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_eq_single m]
  · simp
  · intro a _ h; simp [h]
  · simp

lemma disintegrate [Nonempty X] (P : ProbDist (M × X)) :
    (condChannelOfJoint P).joint P.fst = P := by
  apply law_ext; rintro ⟨m,x⟩; exact condChannelOfJoint_mul P m x


open Classical in
def det (f : X → Y) : DMC X Y where
  trans x y := if f x = y then 1 else 0
  nonneg x y := by split <;> norm_num
  sum_one x := by simp

lemma assoc (T : DMC M X) (W : DMC X Y) (V : DMC Y Z) :
    dmcComp (dmcComp T W) V = dmcComp T (dmcComp W V) := by
  apply ext; intro m z
  simp only [dmcComp,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

lemma det_comp (f : X → Y) (V : DMC Y Z) : dmcComp (det f) V = lift V f := by
  classical
  apply ext; intro x z
  simp [det,dmcComp,lift]

lemma det_power (f : X → Y) (n : ℕ) :
    (det f).power n = det (fun x i => f (x i)) := by
  apply ext; intro x y
  by_cases h : (fun i => f (x i)) = y
  · subst y; simp [DMC.power,det]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [show (det (fun x : Fin n → X => fun i => f (x i))).trans x y = 0 from by simp [det,h]]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [det,hi])

lemma det_info (P : ProbDist X) (W : DMC X Y) (f : Y → Z) :
    mutualInfo ((dmcComp W (det f)).joint P) ≤ mutualInfo (W.joint P) := by
  have he : (W.joint P).map (Prod.map id f) = (dmcComp W (det f)).joint P := by
    classical
    apply law_ext; rintro ⟨x,z⟩
    simp only [ProbDist.map,DMC.joint,dmcComp,det,Fintype.sum_prod_type,
      Prod.map_apply,id_eq,Prod.mk.injEq,Finset.mul_sum]
    rw [Finset.sum_eq_single x]
    · simp
    · intro a _ h; simp [h]
    · simp
  rw [← he]; exact mutualInfo_map_right_le _ _

lemma iso_info (P : ProbDist X) (W : DMC X Y) (e : Y ≃ Z) (V : DMC X Z)
    (h : ∀ x y, W.trans x y = V.trans x (e y)) :
    mutualInfo (W.joint P) = mutualInfo (V.joint P) := by
  classical
  have hf : dmcComp W (det e) = V := by
    apply ext; intro x z
    obtain ⟨y,rfl⟩ := e.surjective z
    simp [dmcComp,det,h]
  have hg : dmcComp V (det e.symm) = W := by
    apply ext; intro x y
    simp [dmcComp,det, Equiv.symm_apply_eq,h]
  exact le_antisymm (hg ▸ det_info P V e.symm) (hf ▸ det_info P W e)

variable {K : ℕ} {A B : Fin K → Type} [∀ j, Fintype (A j)] [∀ j, Fintype (B j)]

def bundle (V : ∀ j, DMC M (A j)) : DMC M (∀ j, A j) where
  trans m a := ∏ i, (V i).trans m (a i)
  nonneg _ _ := Finset.prod_nonneg fun _ _ => DMC.nonneg _ _ _
  sum_one m := by
    rw [← Fintype.prod_sum (fun i => (V i).trans m)]
    simp [DMC.sum_one]

lemma bundle_proj (V : ∀ j, DMC M (A j)) (j : Fin K) :
    dmcComp (bundle V) (det fun x => x j) = V j := by
  classical
  apply ext; intro m y
  let g : ∀ i, A i → ℝ := fun i a => if h : i = j then
    (det (id : A j → A j)).trans (h ▸ a) y else 1
  have hg (a : ∀ i, A i) : (∏ i, g i (a i)) = (det (fun x : ∀ i, A i => x j)).trans a y := by
    rw [Finset.prod_eq_single j]
    · simp [g,det]
    · intro i _ h; simp [g,h]
    · simp
  change (∑ a : ∀ i, A i, (∏ i, (V i).trans m (a i)) * _) = _
  simp_rw [← hg, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i a => (V i).trans m a * g i a), Finset.prod_eq_single j]
  · simp [g,det]
  · intro i _ h; simp [g,h,DMC.sum_one]
  · simp

open Lean in
run_cmd do
  for n in #[``ext, ``comp_tag, ``info_tag, ``transmit_joint, ``disintegrate, ``assoc, ``det_comp, ``det_power, ``det_info, ``iso_info, ``bundle_proj] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Parallel
end
