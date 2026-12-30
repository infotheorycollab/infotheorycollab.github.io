import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.GapTag
import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.Results

noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Gap
open InfoTheory.Bridge Segments Continuity

variable {X Y A : Type} [Fintype X] [Fintype Y] [Fintype A]

theorem score_constant (W : DMC X Y) (P : ProbDist (A × X)) :
    score P Prod.snd W Prod.fst (fun _ => ()) = mutualInfo (pass W P) := by
  classical
  unfold score
  rw [share_cmi _ (ProbDist.uniform (α := Unit)) (fun _ => pass W P)]
  · simp [ProbDist.uniform]
  intro a y u
  simp [Continuity.lift,ProbDist.uniform,ProbDist.map,DMC.joint,Fintype.sum_prod_type,
    pass,ite_and]

variable {q : ℕ}

theorem zero_prefix (hq : 2 ≤ q) (P : ProbDist (A × Letter q)) :
    prefixScore (reveal Prod.fst) (eve hq 0 (by constructor <;> norm_num)) P ≤
      log2 q / 2 := by
  have : NeZero q := ⟨by omega⟩
  let W : DMC (Letter q) (Fin q) := reveal Prod.fst
  let V : DMC (Letter q) (Fin q) := reveal Prod.snd
  have g : score P Prod.snd W Prod.fst (fun _ => ()) ≤ log2 q := by
    have hlog : log2 q = log2 (Fintype.card (Fin q)) := by rw [Fintype.card_fin]
    rw [hlog,score]
    apply info_bound
  have h : 0 ≤ score P Prod.snd V Prod.fst (fun _ => ()) := condMutualInfo_nonneg _
  unfold W at g
  unfold V at h
  rw [prefixScore,← score_constant,← score_constant,eve,score_tags,score_tags]
  linarith

theorem zero_upper (hq : 2 ≤ q)
    (ck : CK (reveal Prod.fst) (eve hq 0 (by constructor <;> norm_num))) :
    single (reveal Prod.fst) (eve hq 0 (by constructor <;> norm_num)) ≤ log2 q / 2 := by
  obtain ⟨A,i,P,e⟩ := ck.1
  rw [← e]
  exact zero_prefix hq P

def legitimate (q : ℕ) (i : Fin 2) : DMC (Letter q) (Fin q) :=
  if i = 0 then reveal Prod.fst else reveal Prod.snd

theorem zero_capacity_upper (hq : 2 ≤ q)
    (ck : CK (reveal Prod.fst) (eve hq 0 (by constructor <;> norm_num))) :
    capacity (D := fun _ => Fin q) (legitimate q) (eve hq 0 (by constructor <;> norm_num)) ≤
      log2 q / 2 := by
  have : NeZero q := ⟨by omega⟩
  refine le_trans (upper (D := fun _ => Fin q) (legitimate q) _ 0) ?_
  simpa [legitimate] using zero_upper hq ck

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Gap
