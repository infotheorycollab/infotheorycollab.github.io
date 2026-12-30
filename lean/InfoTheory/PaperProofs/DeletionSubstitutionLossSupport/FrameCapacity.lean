import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Framing
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open InfoTheory InfoTheory.Bridge Real Filter Topology
variable {α β : Type} [Fintype α] [Fintype β]
variable {n m h : ℕ} {ρ q : ℝ}
noncomputable section
variable (hr : ρ ∈ Interior) (hq : q ∈ Interior)
variable [NeZero h] {P : ProbDist α} {Q : ProbDist β}

theorem observe_pair (x : Word n) (z : Word m)
    (f g u : List Bool → ℝ) (hu : ∀ y v : List Bool, y.length ≤ n → f y + g v ≤ u (y++v)) :
    observe hr hq x f + observe hr hq z g ≤ observe hr hq (Fin.append x z) u := by
  rw [observe_append]
  change _ ≤ ∑ y, (channel hr hq n).trans x y *
    observe hr hq z (fun v => u (unpack y ++ v))
  have hh (y : Output n) :
      f (unpack y) + observe hr hq z g ≤ observe hr hq z (fun v => u (unpack y ++ v)) := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun v _ =>
      mul_le_mul_of_nonneg_left (hu (unpack y) (unpack v) (unpack_length _))
        ((channel hr hq m).nonneg z v))
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,DMC.sum_one,one_mul] at h
    exact h
  have h := Finset.sum_le_sum (s := Finset.univ) (fun y _ =>
    mul_le_mul_of_nonneg_left (hh y) ((channel hr hq n).nonneg x y))
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,DMC.sum_one,one_mul] at h
  exact h

theorem gain_join (f : α → Word n) (g : β → Word m) (A : BlockTest P n h)
    (D : Decoder Q h) :
    gain hr hq P f (localGain A) + gain hr hq Q g (report D.eval h) ≤
      gain hr hq (P.prod Q) (fun x => Fin.append (f x.1) (g x.2)) (report (A.join D).eval h) := by
  unfold gain
  rw [Fintype.sum_prod_type]
  have he (i : α) :
      observe hr hq (f i) (localGain A i) + gain hr hq Q g (report D.eval h) ≤
        ∑ j, Q.pmf j * observe hr hq (Fin.append (f i) (g j)) (report (A.join D).eval h (i,j)) := by
    have hu := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
      mul_le_mul_of_nonneg_left (observe_pair hr hq (f i) (g j) _ _ _ (report_join A D i j))
        (Q.nonneg j))
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,Q.sum_one,one_mul] at hu
    exact hu
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (he i) (P.nonneg i))
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,P.sum_one,one_mul] at hu
  simpa only [gain,ProbDist.prod,mul_assoc,Finset.mul_sum] using hu

theorem gain_repeat (f : α → Word n) (A : BlockTest P n h) (N : ℕ) :
    ∃ (γ : Type) (_ : Fintype γ) (R : ProbDist γ) (g : γ → Word (n*N)) (D : Decoder R h),
      N * gain hr hq P f (localGain A) ≤ gain hr hq R g (report D.eval h) := by
  induction N with
  | zero =>
    let D : Decoder P h := ⟨fun _ _ => 1,fun _ _ => zero_lt_one,
      fun _ => by simp [P.sum_one],fun _ _ _ _ => rfl⟩
    refine ⟨α,inferInstance,P,fun _ _ => false,D,?_⟩
    simp [gain,observe,report,D]
  | succ N ih =>
    obtain ⟨γ,inst,R,g,D,hg⟩ := ih
    rw [Nat.mul_succ,add_comm _ n]
    refine ⟨α × γ,inferInstance,P.prod R,fun i => Fin.append (f i.1) (g i.2),A.join D,?_⟩
    exact le_trans (by rw [Nat.cast_succ,add_mul,one_mul,add_comm]; gcongr)
      (gain_join hr hq f g A D)

theorem block_test_capacity (hn : 0 < n) (f : α → Word n) (A : BlockTest P n h) :
    gain hr hq P f (localGain A) ≤ h*(n*q)*capacity ρ q := by
  have ht : Tendsto (fun N : ℕ => n*N) atTop atTop :=
    tendsto_atTop_mono (f := fun N : ℕ => N) (fun N => Nat.le_mul_of_pos_left _ hn) tendsto_id
  apply ge_of_tendsto (((capacity_limit hr hq).comp ht).const_mul ((h:ℝ)*(n*q)))
  filter_upwards [eventually_gt_atTop 0] with N hN
  obtain ⟨γ,inst,R,g,D,hg⟩ := gain_repeat hr hq f A N
  have hu := hg.trans (report_bound hr hq R g D)
  simp only [Function.comp_apply,rate,dif_pos (show ρ ∈ Interior ∧ q ∈ Interior from ⟨hr,hq⟩)]
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hN : 0 < (N:ℝ))).mp
  refine hu.trans_eq ?_
  have hq' := hq.1
  push_cast
  field_simp

end

run_cmd do
  for result in #[``observe_pair, ``gain_join, ``gain_repeat, ``block_test_capacity] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
