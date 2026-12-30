import InfoTheory.PaperProofs.StationarySecretKeySupport.Cut
import InfoTheory.PaperProofs.StationarySecretKeySupport.Packing

open InfoTheory InfoTheory.Bridge
noncomputable section
namespace InfoTheory.PaperProofs.StationarySecretKey


/-! The four limits in the problem statement. The union event, mutual
information, uniformity deficit and liminf are evaluated on one sequence
of protocols indexed by every natural blocklength. -/
open Filter Topology Classical
variable {J : Source} {n : ℕ} (B : Block J n)

def jointError :=
  ∑ w, if ∃ i ∈ J.active, estimate B i w ≠ w.2 then B.trial.pmf w else 0

def wireInfo := mutualInfo (B.trial.map (Prod.snd ⊙ eve B))
def uniformity := log2 B.k - shannonEntropy (B.trial.map Prod.snd)
def keyRate := log2 B.k / (n:ℝ)

def Operational (J : Source) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∃ Q : ∀ n, Block J n,
    Tendsto (fun n => jointError (Q n)) atTop (𝓝 0) ∧
    Tendsto (fun n => wireInfo (Q n)) atTop (𝓝 0) ∧
    Tendsto (fun n => uniformity (Q n)) atTop (𝓝 0) ∧
    R ≤ liminf (fun n => keyRate (Q n)) atTop

theorem joint_nonneg : 0 ≤ jointError B := by
  apply Finset.sum_nonneg
  intro w _
  split
  · exact B.trial.nonneg _
  · exact le_rfl

theorem member_error (i : Fin J.m) (hi : i ∈ J.active) :
    err B.trial Prod.snd (estimate B i) ≤ jointError B := by
  rw [err_sum]
  apply Finset.sum_le_sum
  intro w _
  by_cases h : estimate B i w ≠ w.2
  · rw [ite_eq_left h,ite_eq_left (show ∃ j ∈ J.active, estimate B j w ≠ w.2 from ⟨i,hi,h⟩)]
  · simp only [h,↓reduceIte]
    split
    · exact B.trial.nonneg _
    · exact le_rfl

theorem union_error {δ : ℝ} (h : ∀ i ∈ J.active, err B.trial Prod.snd (estimate B i) ≤ δ) :
    jointError B ≤ (J.active.card:ℝ)*δ := by
  calc
    _ ≤ ∑ i ∈ J.active, err B.trial Prod.snd (estimate B i) := by
      simp_rw [err_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro w _
      have g (i : Fin J.m) (_ : i ∈ J.active) :
          0 ≤ if estimate B i w ≠ w.2 then B.trial.pmf w else 0 := by
        split
        · exact B.trial.nonneg w
        · exact le_rfl
      split
      next he =>
        obtain ⟨i,hi,t⟩ := he
        have b := Finset.single_le_sum g hi
        rw [ite_eq_left t] at b
        exact b
      next => exact Finset.sum_nonneg g
    _ ≤ ∑ _i ∈ J.active, δ := Finset.sum_le_sum h
    _ = _ := by simp

theorem info_nonneg : 0 ≤ wireInfo B := mutualInfo_nonneg _

theorem uniformity_nonneg : 0 ≤ uniformity B := by
  have : Nonempty (Fin B.k) := ⟨⟨0,B.hk⟩⟩
  apply sub_nonneg.mpr
  simpa only [Fintype.card_fin] using shannonEntropy_le_log2_card (B.trial.map Prod.snd)

theorem deficit_split :
    log2 B.k - HC B.trial Prod.snd (eve B) = wireInfo B + uniformity B := by
  have a : (B.trial.map (Prod.snd ⊙ eve B)).fst = B.trial.map Prod.snd := by
    apply pd_ext
    intro i
    simp only [ProbDist.fst,ProbDist.map,pair,Prod.mk.injEq]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    by_cases h : w.2 = i <;> simp [h]
  have b : (B.trial.map (Prod.snd ⊙ eve B)).snd = B.trial.map (eve B) := by
    apply pd_ext
    intro i
    simp only [ProbDist.snd,ProbDist.map,pair,Prod.mk.injEq]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    by_cases h : eve B w = i <;> simp [h]
  rw [wireInfo,mutualInfo,a,b]
  unfold uniformity HC H
  ring

theorem rate_nonneg : 0 ≤ keyRate B := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast B.hk)) (Real.log_pos (by norm_num)).le

def silent (J : Source) (n : ℕ) : Block J n where
  r := 1
  k := 1
  f := 1
  hk := Nat.zero_lt_one
  rounds := 0
  coins _ := ProbDist.uniform
  send _ _ _ _ _ := 0
  decode _ _ _ _ := 0
  trial := ((iidDist J.P n).prod
    (piProdDist (fun _ : Fin J.m => (ProbDist.uniform : ProbDist (Fin 1))))).map fun w => (w,0)
  marginal := by rw [map_comp_eq]; exact map_ident _

theorem zero_achievable (J : Source) : Achievable J 0 := by
  refine ⟨le_rfl,fun δ hd => ⟨0, fun n _ => ⟨silent J n,?_,?_,?_⟩⟩⟩
  · change (n:ℝ)*(0-δ) ≤ log2 ((1:ℕ):ℝ)
    simpa [log2] using (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n) (neg_nonpos.mpr hd.le))
  · have h : log2 (silent J n).k = 0 := by simp [silent,log2]
    rw [h]
    exact (sub_nonpos.mpr (HC_nonneg _ _ _)).trans hd.le
  · intro i _
    rw [err_sum]
    have a (w : Sample (silent J n)) : estimate (silent J n) i w = w.2 :=
      @Subsingleton.elim (Fin 1) _ _ _
    simpa [a] using hd.le


/-- No assumption about the growth of the key alphabet. -/
theorem rate_bound {R δ : ℝ} (hn : 1 ≤ n) (hδ : δ ≤ 1/6) (h : Good B R δ) :
    keyRate B ≤ 2*shannonEntropy J.P + 8 := by
  obtain ⟨i,hi,ne⟩ := Finset.exists_mem_ne J.two J.ref
  have ht := (good_gap B h i hi).trans (gap_bound B i ne)
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  have he : 0 ≤ log2 B.k :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast B.hk)) (Real.log_pos (by norm_num)).le
  apply (div_le_iff₀ (by linarith : (0:ℝ) < n)).mpr
  linarith only [ht,hp,hδ,mul_le_mul_of_nonneg_right hδ he]

theorem select_sequence {R : ℝ} (h : Achievable J R) :
    ∃ (Q : ∀ n, Block J n) (δ : ℕ → ℝ), Tendsto δ atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, Good (Q n) R (δ n) := by
  let eps (k : ℕ) := 1 / ((k:ℝ)+1)
  choose N g using fun k => h.2 (eps k) (by unfold eps; positivity)
  let level (n : ℕ) := Nat.findGreatest (fun k => N k ≤ n) n
  have t : Tendsto level atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [eventually_ge_atTop k,eventually_ge_atTop (N k)] with n a b
    exact Nat.le_findGreatest a b
  let Q (n : ℕ) := if u : N (level n) ≤ n then (g (level n) n u).choose else silent J n
  refine ⟨Q,eps ∘ level,tendsto_one_div_add_atTop_nhds_zero_nat.comp t,?_⟩
  filter_upwards [eventually_ge_atTop (N 0)] with n hn
  have v : N (level n) ≤ n := Nat.findGreatest_spec (P := fun k => N k ≤ n) (Nat.zero_le n) hn
  simp only [Q, v, ↓reduceDIte, Function.comp_apply]
  exact (g (level n) n v).choose_spec

theorem of_achievable {R : ℝ} (h : Achievable J R) : Operational J R := by
  obtain ⟨Q,δ,t,g⟩ := select_sequence h
  refine ⟨h.1,Q,?_,?_,?_,?_⟩
  · have b := t.const_mul (J.active.card:ℝ)
    rw [mul_zero] at b
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds b
      (Eventually.of_forall fun _ => joint_nonneg _) (g.mono fun n hn => union_error (Q n) hn.2.2)
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
      (Eventually.of_forall fun _ => info_nonneg _)
    filter_upwards [g] with n hn
    exact (le_add_of_nonneg_right (uniformity_nonneg (Q n))).trans
      ((deficit_split (Q n)).symm.le.trans hn.2.1)
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
      (Eventually.of_forall fun _ => uniformity_nonneg _)
    filter_upwards [g] with n hn
    exact (le_add_of_nonneg_left (info_nonneg (Q n))).trans
      ((deficit_split (Q n)).symm.le.trans hn.2.1)
  · have hb : ∀ᶠ n in atTop, keyRate (Q n) ≤ 2*shannonEntropy J.P + 8 := by
      filter_upwards [g,eventually_ge_atTop 1,t.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/6))]
        with n gn hn dn
      exact rate_bound (Q n) hn dn.le gn
    apply le_of_forall_sub_le
    intro ε he
    apply le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le atTop hb)
    filter_upwards [g,eventually_ge_atTop 1,t.eventually (gt_mem_nhds he)] with n gn hn dn
    have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
    apply (le_div_iff₀ hp).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left dn.le _) hp.le).trans gn.1

theorem of_operational {R : ℝ} (h : Operational J R) : Achievable J R := by
  obtain ⟨hr,Q,e,i,u,l⟩ := h
  refine ⟨hr,fun δ hd => eventually_atTop.mp ?_⟩
  have b : IsBoundedUnder (· ≥ ·) atTop (fun n => keyRate (Q n)) :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n => rate_nonneg (Q n))
  have a := eventually_lt_of_lt_liminf ((sub_lt_self R hd).trans_le l) b
  have v := i.add u
  rw [zero_add] at v
  filter_upwards [a,e.eventually (gt_mem_nhds hd),v.eventually (gt_mem_nhds hd),
    eventually_ge_atTop 1] with n hn en vn np
  refine ⟨Q n,?_,(deficit_split _).le.trans vn.le,fun j hj => (member_error _ j hj).trans en.le⟩
  rw [mul_comm]
  exact ((lt_div_iff₀ (Nat.cast_pos.mpr np : (0:ℝ) < n)).mp hn).le

theorem operational_iff (J : Source) (R : ℝ) : Operational J R ↔ Achievable J R :=
  ⟨of_operational,of_achievable⟩

run_cmd do
  for result in #[``joint_nonneg,
      ``member_error,
      ``union_error,
      ``info_nonneg,
      ``uniformity_nonneg,
      ``deficit_split,
      ``rate_nonneg,
      ``zero_achievable,
      ``rate_bound,
      ``select_sequence,
      ``of_achievable,
      ``of_operational,
      ``operational_iff] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.StationarySecretKey
