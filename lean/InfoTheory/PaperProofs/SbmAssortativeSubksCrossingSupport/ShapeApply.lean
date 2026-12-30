import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.ShapeScalar
import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.ShapeLimit
/-! Passage from scalar tests to the geometric path inequality. -/
open Set Filter Topology
namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
noncomputable section
set_option linter.deprecated false

variable {q : ℕ} {c p t x : ℝ} {P : Fin q → ℝ}

theorem hybrid_pos (hq : 3 ≤ q) (hc : 0 ≤ c) (hP : P ∈ stdSimplex ℝ (Fin q))
    (hne : P ≠ fun _ => 1 / (q:ℝ)) : 0 < hybrid c P := by
  have qp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have d : (q:ℝ)*P i ≠ 1 := by
    intro he
    exact hi ((eq_div_iff qp.ne').mpr (by linarith))
  have zero : ∑ j, (P j - 1/(q:ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib,hP.2]
    simp [qp.ne']
  rw [← zero,hybrid]
  apply Finset.sum_lt_sum
  · intro j _
    have hh := Real.self_sub_one_le_mul_log (mul_nonneg qp.le (hP.1 j))
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply (mul_le_mul_iff_right₀ qp).mp
    rw [mul_sub,mul_one_div_cancel qp.ne']
    linarith
  · refine ⟨i,Finset.mem_univ _,?_⟩
    have hh := Real.self_sub_one_lt_mul_log (mul_nonneg qp.le (hP.1 i)) d
    apply lt_add_of_lt_of_nonneg _ (by positivity)
    apply (mul_lt_mul_iff_right₀ qp).mp
    rw [mul_sub,mul_one_div_cancel qp.ne']
    linarith

theorem R_nonneg_path (hq : 3 ≤ q) (hc : 0 ≤ c) (ht : t ∈ domain q)
    (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ R q c t x := by
  have z := unit_domain hq (show (0:ℝ) ∈ Icc 0 1 by simp)
  have htx : t*x ∈ domain q := by
    have hh := (show Convex ℝ (domain q) from convex_Icc _ _) ht z hx.1
      (sub_nonneg.mpr hx.2) (by ring)
    simpa [smul_eq_mul,mul_comm] using hh
  exact div_nonneg (mul_nonneg (sq_nonneg t) (H_offset_pos hq hc htx).le)
    (H_offset_pos hq hc (unit_domain hq hx)).le

def partialR (q : ℕ) (c p t : ℝ) (n : ℕ) (x : ℝ) :=
  ∑ k ∈ Finset.range n, p^k * R q c (t^(k+1)) x

def partialD (c p t : ℝ) (n : ℕ) (P : Fin q → ℝ) :=
  ∑ k ∈ Finset.range n, p^k * hybrid c (potts (t^(k+1)) P)

def Edge (q : ℕ) (c : ℝ) := ∀ u : ℝ, 0 < u → u < 1 → ∀ y ∈ Icc (0:ℝ) 1,
  R q c u y + c*q*(R q c u y - u^2) < q*u^2/(1-u+q*u)

theorem partialR_edge (e : Edge q c) (ht : 0 < t) (ht' : t < 1)
    (hp : 0 ≤ p) (hx : x ∈ Icc (0:ℝ) 1) {n : ℕ} (hn : 0 < n) :
    partialR q c p t n x + c*q*(partialR q c p t n x - mass p t n) <
      pottsTrace q p t n 1 := by
  have hh (k : ℕ) : R q c (t^(k+1)) x + c*q*(R q c (t^(k+1)) x - (t^(k+1))^2) <
      pottsG q (t^(k+1)) 1 := by
    simpa [pottsG,pottsDen] using e (t^(k+1)) (by positivity)
      (pow_lt_one₀ ht.le ht' (by omega)) x hx
  unfold partialR mass pottsTrace
  rw [← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  have rep (k : ℕ) : p^k * R q c (t^(k+1)) x +
      c*q*(p^k * R q c (t^(k+1)) x - p^k * (t^(k+1))^2) =
      p^k * (R q c (t^(k+1)) x + c*q*(R q c (t^(k+1)) x - (t^(k+1))^2)) := by ring
  simp_rw [rep]
  exact Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (hh k).le (pow_nonneg hp k))
    ⟨0,Finset.mem_range.mpr hn,by simpa using hh 0⟩

theorem partial_heavy (hq : 3 ≤ q) (hc : 0 ≤ c) (hx : x ∈ Icc (0:ℝ) 1)
    (n : ℕ) : ∑ k ∈ Finset.range n, p^k * hybridF q c (t^(k+1)*x) =
      partialR q c p t n x * hybridF q c x := by
  rw [partialR,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_assoc]
  congr 1
  have he (y : ℝ) : hybridF q c y = (H q y + c*(q-1)/2)*y^2 := by
    rw [hybridF,F_eq,add_mul]
  rw [he,he,R,← mul_assoc,div_mul_cancel₀ _ (H_offset_pos hq hc (unit_domain hq hx)).ne']
  ring

theorem interior_bound (hq : 3 ≤ q) (hc : 0 ≤ c) (hp : 0 ≤ p) (hp' : p < 1)
    (ht : t < 1) (hl : -1 < (q-1:ℝ)*t) (hne : t ≠ 0)
    (edge : 0 < t → Edge q c) (hP : P ∈ stdSimplex ℝ (Fin q)) (hd : 0 < hybrid c P)
    (n : ℕ) (hn : 0 < n) :
    ∃ x ∈ Icc (0:ℝ) 1, partialD c p t (2*n) P ≤ pathR q c p t x * hybrid c P := by
  have h₂ : 2 ≤ q := by omega
  have d := (domain_iff h₂).mpr (show -1 ≤ (q-1:ℝ)*t ∧ -1 ≤ -t by constructor <;> linarith)
  have cont : ContinuousOn (partialR q c p t (2*n)) (Icc (0:ℝ) 1) := by
    apply continuousOn_finsetSum
    intro k _
    exact continuousOn_const.mul ((R_joint hq hc).comp
      (f := fun y => (t^(k+1),y)) (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hy => ⟨mem_univ _,hy⟩))
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) cont
  have hμ : 0 < partialR q c p t (2*n) x := by
    apply lt_of_lt_of_le _ (hm (left_mem_Icc.mpr zero_le_one))
    unfold partialR
    simp_rw [R_zero h₂ hc]
    exact Finset.sum_pos' (fun k _ => by positivity)
      ⟨0, Finset.mem_range.mpr (by omega), by simpa using sq_pos_of_ne_zero hne⟩
  refine ⟨x,hx,le_trans (finite_contraction hq P hP ht hl hp hp'.le hμ ?_ ?_) ?_⟩
  · intro ht0
    have pos := lt_of_le_of_ne ht0 (Ne.symm hne)
    exact partialR_edge (edge pos) pos ht hp hx (by omega)
  · intro y hy
    have hy' : y ∈ Icc (0:ℝ) 1 := ⟨hy.1,hy.2.le⟩
    rw [partial_heavy hq hc hy']
    apply mul_le_mul_of_nonneg_right (hm hy')
    unfold hybridF
    rw [F_eq,← add_mul]
    exact mul_nonneg (H_offset_pos hq hc (unit_domain hq hy')).le (sq_nonneg _)
  · apply mul_le_mul_of_nonneg_right _ hd.le
    exact (pathR_summable hq hc hp hp' d hx).sum_le_tsum _ (fun k _ =>
      mul_nonneg (pow_nonneg hp k) (R_nonneg_path hq hc (pow_domain hq d _) hx))

theorem continuous_potts (hq : 3 ≤ q) (c : ℝ) (P : Fin q → ℝ) :
    Continuous (fun u => hybrid c (potts u P)) := by
  simp_rw [hybrid_potts (show 0 < q by omega)]
  apply continuous_finsetSum
  intro i _
  have d : Continuous (fun u => pottsDen q u (P i)) := by unfold pottsDen; fun_prop
  exact ((Real.continuous_mul_log.comp d).add
    (continuous_const.mul ((d.sub continuous_const).pow 2))).div_const _

/-- The graph of a finite truncation bound is closed in the channel parameter
after projecting out the compact test coordinate. -/
theorem truncation_bound (hq : 3 ≤ q) (hc : 0 ≤ c) (hp : 0 ≤ p) (hp' : p < 1)
    (ht : t < 1) (hl : -1 ≤ (q-1:ℝ)*t) (hne : t ≠ 0)
    (edge : 0 < t → Edge q c) (hP : P ∈ stdSimplex ℝ (Fin q)) (hd : 0 < hybrid c P)
    (n : ℕ) (hn : 0 < n) :
    ∃ x ∈ Icc (0:ℝ) 1, partialD c p t (2*n) P ≤ pathR q c p t x * hybrid c P := by
  rcases hl.eq_or_lt with he|hi
  · have q1 := sub_pos.mpr (q_gt (show 2 ≤ q by omega))
    have neg : t < 0 := by by_contra! h; linarith [mul_nonneg q1.le h]
    let S := domain q ×ˢ Icc (0:ℝ) 1
    let A := {z : ℝ × ℝ | z ∈ S ∧ partialD c p z.1 (2*n) P ≤ pathR q c p z.1 z.2 * hybrid c P}
    have compact : IsCompact S := isCompact_Icc.prod isCompact_Icc
    have cont : ContinuousOn (fun z : ℝ × ℝ => partialD c p z.1 (2*n) P) S := by
      apply continuousOn_finsetSum
      intro k _
      exact continuousOn_const.mul ((continuous_potts hq c P).comp
        (continuous_fst.pow (k+1))).continuousOn
    have closed : IsClosed A := compact.isClosed.isClosed_le cont
      ((pathR_joint hq hc hp hp').mul continuousOn_const)
    have proj : IsClosed (Prod.fst '' A) :=
      ((compact.of_isClosed_subset closed (fun _ hz => hz.1)).image continuous_fst).isClosed
    have sub : Ioo t 0 ⊆ Prod.fst '' A := by
      intro u hu
      have hl' : -1 < (q-1:ℝ)*u := he.trans_lt (mul_lt_mul_of_pos_left hu.1 q1)
      have du : u ∈ domain q := (domain_iff (by omega)).mpr ⟨hl'.le,by linarith [hu.2]⟩
      obtain ⟨x,hx,hh⟩ := interior_bound hq hc hp hp' (hu.2.trans zero_lt_one) hl'
        hu.2.ne (fun ht0 => (not_lt.mpr hu.2.le ht0).elim) hP hd n hn
      exact ⟨(u,x),⟨⟨du,hx⟩,hh⟩,rfl⟩
    have member : t ∈ closure (Ioo t 0) := by rw [closure_Ioo neg.ne]; exact ⟨le_rfl,neg.le⟩
    obtain ⟨⟨u,x⟩,hu,rfl⟩ := closure_minimal sub proj member
    exact ⟨x,hu.1.2,hu.2⟩
  · exact interior_bound hq hc hp hp' ht hi hne edge hP hd n hn

def pathD (c p t : ℝ) (P : Fin q → ℝ) :=
  ∑' k : ℕ, p^k * hybrid c (potts (t^(k+1)) P)

theorem pathD_summable (hq : 3 ≤ q) (hp : 0 ≤ p) (hp' : p < 1) (ht : t ∈ domain q)
    (c : ℝ) (P : Fin q → ℝ) :
    Summable (fun k : ℕ => p^k * hybrid c (potts (t^(k+1)) P)) := by
  have comp : IsCompact (domain q) := isCompact_Icc
  obtain ⟨B,hB⟩ := comp.exists_bound_of_continuousOn (continuous_potts hq c P).continuousOn
  apply Summable.of_norm_bounded ((summable_geometric_of_lt_one hp hp').mul_right B)
  intro k
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hp k)]
  exact mul_le_mul_of_nonneg_left (hB _ (pow_domain hq ht _)) (pow_nonneg hp k)

theorem pathD_bound (hq : 3 ≤ q) (hc : 0 ≤ c) (hp : 0 ≤ p) (hp' : p < 1)
    (ht : t < 1) (hl : -1 ≤ (q-1:ℝ)*t) (hne : t ≠ 0)
    (edge : 0 < t → Edge q c) (hP : P ∈ stdSimplex ℝ (Fin q))
    (hu : P ≠ fun _ => 1 / (q:ℝ)) :
    pathD c p t P ≤ maxR q c p t * hybrid c P := by
  have hd := hybrid_pos hq hc hP hu
  have d : t ∈ domain q := (domain_iff (by omega)).mpr ⟨hl,by linarith⟩
  have tend : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show id n ≤ 2*n by simp; omega) tendsto_id
  apply le_of_tendsto ((pathD_summable hq hp hp' d c P).hasSum.tendsto_sum_nat.comp tend)
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨x,hx,hh⟩ := truncation_bound hq hc hp hp' ht hl hne edge hP hd n hn
  exact hh.trans (mul_le_mul_of_nonneg_right (pathR_le_maxR hq hc hp hp' d hx) hd.le)

end
end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing

open Lean InfoTheory.PaperProofs.SbmAssortativeSubksCrossing in
run_cmd do
  for ax in ← Lean.collectAxioms ``pathD_bound do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
