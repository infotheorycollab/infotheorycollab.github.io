import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.Leakage
import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.ContinuityPrefix

/-! Concatenation of independently randomized encoders for the same message. -/
noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Segments
open Finset InfoTheory.Bridge Continuity

variable {M X Y T : Type} [Fintype M] [Fintype X] [Fintype Y] [Fintype T]
  {K : ℕ} {Z : Fin K → Type} [∀ j, Fintype (Z j)]

def cascade (A : DMC M X) (W : DMC X Y) : DMC M Y where
  trans m y := ∑ x, A.trans m x * W.trans x y
  nonneg m y := sum_nonneg fun x _ => mul_nonneg (A.nonneg _ _) (W.nonneg _ _)
  sum_one m := by rw [sum_comm]; simp [← mul_sum,W.sum_one,A.sum_one]

theorem transmitted_eq (P : ProbDist M) (A : DMC M X) (W : DMC X Y) :
    transmitted W (A.joint P) = (cascade A W).joint P := by
  classical
  apply law_ext
  rintro ⟨m,y⟩
  simp [transmitted,lift,DMC.joint,ProbDist.map,Fintype.sum_prod_type,ite_and,
    cascade,mul_sum,mul_assoc]

def bundled (V : ∀ j, DMC M (Z j)) : DMC M (∀ j, Z j) where
  trans m y := ∏ i, (V i).trans m (y i)
  nonneg m y := prod_nonneg fun i _ => (V i).nonneg _ _
  sum_one m := by rw [← Fintype.prod_sum]; exact prod_eq_one fun i _ => (V i).sum_one _

theorem bundle_coord (P : ProbDist M) (V : ∀ j, DMC M (Z j)) (i : Fin K) :
    mutualInfo ((V i).joint P) ≤ mutualInfo ((bundled V).joint P) := by
  classical
  have h := mutualInfo_map_right_le ((bundled V).joint P) (fun y => y i)
  have e : ((bundled V).joint P).map (Prod.map id fun y => y i) = (V i).joint P := by
    apply law_ext
    rintro ⟨m,z⟩
    have hm := subblock_marginal (ProbDist.uniform (α := Unit))
      (fun j => lift (V j) (fun _ : Unit => m))
      (lift (bundled V) (fun _ : Unit => m)) (fun _ _ => rfl) i
    have g := congrArg (fun Q => Q.pmf z) hm
    simp [ProbDist.map,ProbDist.snd,ProbDist.uniform,DMC.joint,lift] at g
    simp [ProbDist.map,Fintype.sum_prod_type,ite_and,DMC.joint]
    rw [← g, mul_sum]
    exact sum_congr rfl fun x _ => by split <;> simp
  exact e ▸ h

variable (n : Fin K → ℕ)
abbrev Block (X : Type) := ∀ j, Fin (n j) → X
abbrev Index := Σ j, Fin (n j)

def order (X : Type) : (Fin (Fintype.card (Index n)) → X) ≃ Block n X :=
  (Equiv.arrowCongr (Fintype.equivFin (Index n)).symm (Equiv.refl X)).trans
    (Equiv.piCurry fun j (_ : Fin (n j)) => X)

theorem power_order (W : DMC X Y) (x : Fin (Fintype.card (Index n)) → X)
    (y : Fin (Fintype.card (Index n)) → Y) :
    (W.power _).trans x y = ∏ j, (W.power (n j)).trans (order n X x j) (order n Y y j) := by
  unfold DMC.power
  dsimp only
  rw [← Equiv.prod_comp (Fintype.equivFin (Index n)) (fun i => W.trans (x i) (y i)),
    Fintype.prod_sigma]
  rfl

variable (enc : ∀ j, DMC M (Fin (n j) → X))

def combine : DMC M (Fin (Fintype.card (Index n)) → X) where
  trans m x := (bundled enc).trans m (order n X x)
  nonneg m x := (bundled enc).nonneg m _
  sum_one m := by
    rw [Equiv.sum_comp (order n X)]
    exact (bundled enc).sum_one m

theorem collapse (W : DMC X Y) (m : M) (y : Fin (Fintype.card (Index n)) → Y) :
    (cascade (combine n enc) (W.power _)).trans m y =
      (bundled (fun j => cascade (enc j) (W.power (n j)))).trans m (order n Y y) := by
  unfold cascade combine bundled
  dsimp only
  simp_rw [power_order, ← prod_mul_distrib]
  rw [ Fintype.prod_sum (fun (j : Fin K) (x : Fin (n j) → X) => (enc j).trans m x * (W.power (n j)).trans x (order n Y y j))]
  exact Equiv.sum_comp (order n X) (fun x => ∏ j,
    (enc j).trans m (x j) * (W.power (n j)).trans (x j) (order n Y y j))

theorem reindex (P : ProbDist M) (A : DMC M X) (B : DMC M Y) (e : X ≃ Y)
    (h : ∀ m x, A.trans m x = B.trans m (e x)) :
    mutualInfo (A.joint P) = mutualInfo (B.joint P) := by
  classical
  have dir {D F : Type} [Fintype D] [Fintype F] (U : DMC M D) (V : DMC M F)
      (f : D ≃ F) (g : ∀ m x, U.trans m x = V.trans m (f x)) :
      mutualInfo (V.joint P) ≤ mutualInfo (U.joint P) := by
    have hh := mutualInfo_map_right_le (U.joint P) f
    have he : (U.joint P).map (Prod.map id f) = V.joint P := by
      apply law_ext
      rintro ⟨m,y⟩
      simp [ProbDist.map,Fintype.sum_prod_type,DMC.joint,ite_and,g,
        ← Equiv.eq_symm_apply]
    rwa [he] at hh
  exact le_antisymm (dir B A e.symm fun m y => by rw [h,e.apply_symm_apply]) (dir A B e h)

def scheme (P : ProbDist M) (hn : 0 < Fintype.card (Index n)) : Prefix X :=
  ⟨_,hn,M,(combine n enc).joint P⟩

theorem scheme_info (W : DMC X Y) (P : ProbDist M) (hn : 0 < Fintype.card (Index n)) :
    blockInfo W (scheme n enc P hn) =
      mutualInfo ((bundled (fun j => cascade (enc j) (W.power (n j)))).joint P) := by
  change mutualInfo (transmitted (W.power _) ((combine n enc).joint P)) = _
  rw [transmitted_eq]
  exact reindex P _ _ (order n Y) (collapse n enc W)

theorem scheme_receiver (W : DMC X Y) (P : ProbDist M) (hn : 0 < Fintype.card (Index n))
    (i : Fin K) :
    mutualInfo ((cascade (enc i) (W.power (n i))).joint P) ≤
      blockInfo W (scheme n enc P hn) := by
  rw [scheme_info]
  exact bundle_coord (Z := fun j => Fin (n j) → Y) P (fun j => cascade (enc j) (W.power (n j))) i

theorem scheme_eve (W : DMC X Y) (P : ProbDist M) (hn : 0 < Fintype.card (Index n)) :
    blockInfo W (scheme n enc P hn) ≤
      ∑ i, mutualInfo ((cascade (enc i) (W.power (n i))).joint P) := by
  rw [scheme_info]
  exact leakage_subadd (Z := fun j => Fin (n j) → Y) P (fun j => cascade (enc j) (W.power (n j))) _ (fun _ _ => rfl)

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Segments
