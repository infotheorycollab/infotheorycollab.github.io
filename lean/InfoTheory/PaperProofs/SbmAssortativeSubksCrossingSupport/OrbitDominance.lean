import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.OrbitGap
import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.OrbitSeries

/-! Threshold existence, uniqueness and strict comparison. The single-edge
coefficient is expressed in its one-heavy form, maxR q 0 0 t. -/
noncomputable section
namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
open Set Filter Topology Real
variable {q : ℕ} {t c x p d : ℝ}

def pathThreshold (q : ℕ) (c t : ℝ) :=
  Classical.epsilon fun d => 1 < d ∧ pathValue q c t d = 1

private theorem geom_cancel {u : ℝ} (hu : 0 < u) (hu' : u < 1)
    (hp : p ∈ Ioo 0 1) : (1/u - p)*(u / (1-p*u)) = 1 := by
  have hn := sub_pos.mpr ((mul_le_of_le_one_right hp.1.le hu'.le).trans_lt hp.2)
  rw [← mul_div_assoc,div_eq_iff hn.ne',sub_mul,one_div,inv_mul_cancel₀ hu.ne',one_mul]

theorem pathValue_ks (hq : 3 ≤ q) (hc : 0 ≤ c) (ht : t ∈ domain q) (hu : t < 1)
    (hn : t ≠ 0) : 1 < pathValue q c t (1/t^2) := by
  have h := sq_pos_of_ne_zero hn
  have h' := (sq_lt_one_iff_abs_lt_one _).mpr (path_abs_lt hq ht hu)
  have hd := (one_lt_div h).mpr h'
  have hp := pathProb_mem hd
  exact (geom_cancel h h' hp).symm.trans_lt
    (mul_lt_mul_of_pos_left (maxR_baseline_gap hq hc hp.1.le hp.2 ht hu hn)
      (sub_pos.mpr (hp.2.trans hd)))

theorem pathValue_edge (hq : 3 ≤ q) (ht : t ∈ domain q) (hu : t < 1)
    (hn : t ≠ 0) : pathValue q 0 t (1 / maxR q 0 0 t) < 1 := by
  have h := (sq_pos_of_ne_zero hn).trans (edge_strict hq ht hu hn)
  have h' := edge_upper hq ht hu
  have hd := (one_lt_div h).mpr h'
  have hp := pathProb_mem hd
  exact (mul_lt_mul_of_pos_left (maxR_edge_gap hq hp.1 hp.2 ht hu hn)
    (sub_pos.mpr (hp.2.trans hd))).trans_eq (geom_cancel h h' hp)

theorem pathThreshold_spec (hq : 3 ≤ q) (hc : 0 ≤ c) (ht : t ∈ domain q) (hu : t < 1)
    (hn : t ≠ 0) : 1 < pathThreshold q c t ∧ pathValue q c t (pathThreshold q c t) = 1 := by
  refine Classical.epsilon_spec (p := fun d => 1 < d ∧ pathValue q c t d = 1) ?_
  have h := sq_pos_of_ne_zero hn
  have h' := (sq_lt_one_iff_abs_lt_one _).mpr (path_abs_lt hq ht hu)
  have hd := (one_lt_div h).mpr h'
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hd.le
    ((pathValue_continuous hq hc ht hu).mono Icc_subset_Ici_self)
    (show (1:ℝ) ∈ Icc (pathValue q c t 1) (pathValue q c t (1/t^2)) from
      ⟨by rw [pathValue_one]; norm_num, (pathValue_ks hq hc ht hu hn).le⟩)
  refine ⟨x,lt_of_le_of_ne hx.1 ?_,he⟩
  intro e
  rw [← e,pathValue_one] at he
  exact zero_ne_one he

theorem pathThreshold_unique (hq : 3 ≤ q) (hc : 0 ≤ c) (ht : t ∈ domain q) (hu : t < 1)
    (hn : t ≠ 0) (hd : 1 < d) (he : pathValue q c t d = 1) : d = pathThreshold q c t := by
  have h := pathThreshold_spec hq hc ht hu hn
  exact (pathValue_strict hq hc ht hu hn).injOn hd h.1 (he.trans h.2.symm)

theorem pathThreshold_lt_ks (hq : 3 ≤ q) (hc : 0 ≤ c) (ht : t ∈ domain q) (hu : t < 1)
    (hn : t ≠ 0) : pathThreshold q c t < 1/t^2 := by
  have h := pathThreshold_spec hq hc ht hu hn
  have hd := (one_lt_div (sq_pos_of_ne_zero hn)).mpr
    ((sq_lt_one_iff_abs_lt_one _).mpr (path_abs_lt hq ht hu))
  exact ((pathValue_strict hq hc ht hu hn).lt_iff_lt h.1 hd).mp
    (h.2.trans_lt (pathValue_ks hq hc ht hu hn))

theorem strict_dominance (hq : 3 ≤ q) (hc : 0 < c) (ht : t ∈ domain q) (hu : t < 1)
    (hn : t ≠ 0) : 1 / maxR q 0 0 t < pathThreshold q 0 t ∧
      pathThreshold q 0 t < pathThreshold q c t ∧ pathThreshold q c t < 1/t^2 := by
  have h := pathThreshold_spec hq le_rfl ht hu hn
  have h' := pathThreshold_spec hq hc.le ht hu hn
  have hd := (one_lt_div ((sq_pos_of_ne_zero hn).trans (edge_strict hq ht hu hn))).mpr
    (edge_upper hq ht hu)
  have hp := pathProb_mem h.1
  refine ⟨((pathValue_strict hq le_rfl ht hu hn).lt_iff_lt hd h.1).mp
    ((pathValue_edge hq ht hu hn).trans_eq h.2.symm),?_,pathThreshold_lt_ks hq hc.le ht hu hn⟩
  apply ((pathValue_strict hq hc.le ht hu hn).lt_iff_lt h.1 h'.1).mp
  exact (mul_lt_mul_of_pos_left (maxR_hybrid_lt hq hc hp.1.le hp.2 ht hu hn)
    (sub_pos.mpr (hp.2.trans h.1))).trans_eq (h.2.trans h'.2.symm)
run_cmd do
  for result in #[``strict_dominance, ``pathThreshold_spec, ``pathThreshold_unique, ``pathThreshold_lt_ks] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
