import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Decoder
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open InfoTheory InfoTheory.Bridge Real Filter Topology
variable {α β : Type} [Fintype α] [Fintype β]
variable {n m h : ℕ} {ρ q : ℝ}
noncomputable section

def disp (r : Fin h) (k : ℕ) := (r.val+k)/h
def middle (h j : ℕ) (y : List Bool) := (y.drop h).take (h*j - h)

structure BlockTest (P : ProbDist α) (n h : ℕ) where
  eval : ℕ → α → List Bool → ℝ
  pos : ∀ j i y, 0 < eval j i y
  total : ∀ g : ℕ → List Bool, ∑ j ∈ Finset.range (n+h), ∑ i, P.pmf i * eval j i (g j) ≤ 1

variable [NeZero h] {P : ProbDist α} {Q : ProbDist β}
def BlockTest.join (A : BlockTest P n h) (D : Decoder Q h) : Decoder (P.prod Q) h where
  eval x y := ∑ j ∈ Finset.range (n+h), A.eval j x.1 (middle h j y) * D.eval x.2 (y.drop (h*j))
  pos x y := by
    apply Finset.sum_pos
    · intro j _
      exact mul_pos (A.pos _ _ _) (D.pos _ _)
    exact ⟨0,Finset.mem_range.mpr (by have := NeZero.pos h; omega)⟩
  total y := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine le_trans (Finset.sum_le_sum ?_) (A.total (fun j => middle h j y))
    intro j _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro i _
    calc
      _ = P.pmf i * A.eval j i (middle h j y) *
          ∑ k, Q.pmf k * D.eval k (y.drop (h*j)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        simp only [ProbDist.prod]
        ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (P.nonneg i) (A.pos _ _ _).le) (D.total _)
  skip x y z e := by
    apply Finset.sum_congr rfl
    intro j _
    unfold middle
    rw [e,D.skip x.2 (y.drop (h*j)) (z.drop (h*j)) (by
      rw [List.drop_drop,List.drop_drop,Nat.add_comm _ h,← List.drop_drop,← List.drop_drop,e])]

theorem disp_end (r : Fin h) (k : ℕ) :
    h*disp r k + (r+⟨k%h,Nat.mod_lt _ (NeZero.pos h)⟩ : Fin h).val = r.val+k := by
  rw [disp,Fin.val_add,Nat.add_mod_mod,add_comm,Nat.mod_add_div]

theorem crop_append (r : Fin h) (y z : List Bool) :
    middle h (disp r y.length) (List.replicate r.val false ++ (y ++ z)) =
    (y.drop (h-r.val)).take (h*disp r y.length-h) := by
  have e := disp_end r y.length
  have hle : h*disp r y.length ≤ r.val + y.length :=
    le_trans (Nat.le_add_right _ _) e.le
  have ht : h*disp r y.length-h ≤ (y.drop (h-r.val)).length := by
    rw [List.length_drop, Nat.sub_le_iff_le_add]
    exact hle.trans (by omega)
  unfold middle
  rw [List.drop_append,List.length_replicate,
    List.drop_eq_nil_of_le (show (List.replicate r.val false).length ≤ h by simp [r.isLt.le]),
    List.nil_append,List.drop_append,List.take_append_of_le_length ht]

theorem tail_append (r : Fin h) (y z : List Bool) :
    ((List.replicate r.val false ++ (y ++ z)).drop (h*disp r y.length)).drop h =
    (List.replicate (r+⟨y.length%h,Nat.mod_lt _ (NeZero.pos h)⟩ : Fin h).val false ++ z).drop h := by
  have e := disp_end r y.length
  let t := (r+⟨y.length%h,Nat.mod_lt _ (NeZero.pos h)⟩ : Fin h)
  have ht := t.isLt
  change h*disp r y.length + t.val = _ at e
  rw [List.drop_drop,← List.append_assoc,List.drop_append,
    List.drop_eq_nil_of_le (by rw [List.length_append,List.length_replicate]; omega),
    List.nil_append,List.length_append,List.length_replicate,List.drop_append,
    List.drop_eq_nil_of_le (show (List.replicate t.val false).length ≤ h by rw [List.length_replicate];exact ht.le),
    List.nil_append,List.length_replicate]
  change _ = z.drop (h-t.val)
  congr 1
  omega

def localGain (A : BlockTest P n h) (i : α) (y : List Bool) :=
  ∑ r : Fin h, log (A.eval (disp r y.length) i ((y.drop (h-r.val)).take (h*disp r y.length-h)))

theorem report_join (A : BlockTest P n h) (D : Decoder Q h)
    (i : α) (k : β) (y z : List Bool) (hy : y.length ≤ n) :
    localGain A i y + report D.eval h k z ≤ report (A.join D).eval h (i,k) (y++z) := by
  let e := Equiv.addRight (⟨y.length%h,Nat.mod_lt _ (NeZero.pos h)⟩ : Fin h)
  unfold localGain report
  rw [← Equiv.sum_comp e (fun r => log (D.eval k (List.replicate r.val false ++ z))),
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r _
  rw [← log_mul (A.pos _ _ _).ne' (D.pos _ _).ne']
  apply log_le_log (mul_pos (A.pos _ _ _) (D.pos _ _))
  have hr : disp r y.length ∈ Finset.range (n+h) :=
    Finset.mem_range.mpr (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun j => A.eval j i (middle h j (List.replicate r.val false ++ (y++z))) *
      D.eval k ((List.replicate r.val false ++ (y++z)).drop (h*j)))
    (fun _ _ => mul_nonneg (A.pos _ _ _).le (D.pos _ _).le) hr)
  rw [crop_append,D.skip k _ _ (tail_append r y z)]
  exact le_rfl

end

run_cmd do
  for result in #[``disp_end, ``crop_append, ``tail_append, ``report_join] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
