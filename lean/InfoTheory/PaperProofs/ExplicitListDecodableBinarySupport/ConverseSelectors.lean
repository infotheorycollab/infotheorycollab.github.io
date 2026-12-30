import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.ConverseWitness

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
open Real Set Filter Topology
open scoped Classical BigOperators




variable {s N q m : ℕ} {p ε : ℝ} {T Ω : Type} [Fintype T] [Fintype Ω] [Nonempty Ω]
    {G : Grid T p ε} (P : Plan s m N q) (E : Trial s m N q G Ω)
    (W : Ω → Finset Ω) (τ : ℝ)


abbrev Index (s N : ℕ) (T : Type) := Fin s × Fin N × T

def observed (a : Index s N T) := pair (past E.X a.1.val) (E.Y a.2)
def symbol (a : Index s N T) := symb E.X a.1 a.2.1
def limits (a : Index s N T) := P.ell a.1

variable {B : ℝ} (H : Strategy P E W τ B)

def passes (w : Ω) (j : Fin s) := (H j w).S

def lists (a : Index s N T) (w : Ω) :=
  P.menu a.1 a.2.1 (past E.X a.1.val w) (H a.1 w).S (E.Y a.2 w)

def loss := penalty (observed E) (symbol E) W (lists P E W τ H) (limits P)

lemma loss_pos (a : Index s N T) (w : Ω) : 0 ≤ loss P E W τ H a w :=
  penalty_pos _ _ _ _ _ _ _

lemma loss_attacked (j : Fin s) (i : Fin N) (w : Ω) (hi : i ∈ (H j w).D) (ha : i ∈ (H j w).A) :
    τ*m ≤ ∑ t, loss P E W τ H (j,i,t) w := by
  obtain ⟨t,ht⟩ := Option.ne_none_iff_exists'.mp ((H j w).fin i ha)
  have hr : rare P E W τ j i w t := by
    have h : eligible (rare P E W τ j i w) (marker P E W τ j i w) := mark_bad _ _
    rw [ht] at h
    exact h
  have hh : symbol E (j,i,t) w ∈ lists P E W τ H (j,i,t) w := by
    have h := (H j w).ok.1 i hi
    simpa [received,ha,ht,lists,past,symbol,symb] using h
  apply le_trans _ (Finset.single_le_sum (f:=fun t => loss P E W τ H (j,i,t) w)
    (fun _ _ => loss_pos _ _ _ _ _ _ _) (Finset.mem_univ t))
  rw [loss,penalty,ite_eq_left hh]
  apply le_trans _ (le_max_left _ _)
  change τ*m ≤ after E.X W (E.Y (i,t)) j i w - log (P.ell j)
  unfold rare threshold at hr
  linarith

lemma loss_total {k : ℝ} (hk : phi (observed E) (symbol E) W -
    phi (observed E) (symbol E) (pair W (passes P E W τ H)) ≤
      k*log (Fintype.card (Fin s → Fin P.A))) :
    av (fun w => ∑ j, ∑ i, ∑ t, loss P E W τ H (j,i,t) w) ≤
      k*(s*log P.A) + s*(N*(Fintype.card T:ℝ))*2 := by
  have h := penalty_bound (observed E) (symbol E) W (passes P E W τ H) (lists P E W τ H)
    (limits P) (fun a x w hu he => by
      have he' : (H a.1 x).S = (H a.1 w).S := congrFun he a.1
      simp only [observed,pair,Prod.mk.injEq] at hu
      unfold lists
      rw [hu.1,hu.2,he']) (fun a => P.hell _) (fun _ _ => P.local_cap _ _ _ _ _) hk
  simpa only [Index,Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,log_pow,loss] using h


open Lean in
run_cmd do
  for n in #[``loss_pos, ``loss_attacked, ``loss_total] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
end
