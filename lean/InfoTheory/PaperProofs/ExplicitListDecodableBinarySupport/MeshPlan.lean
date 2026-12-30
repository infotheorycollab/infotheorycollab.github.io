import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.MeshCover
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.LevelBounds

/-! From an integral margin to a finite list of active thresholds.
Every threshold has exactly the same product of agreement and effective rate. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Mesh
open Real Set Filter Topology

structure Plan (p b e r : ℝ) where
  n : ℕ
  w : ℝ
  a : Fin n → ℝ
  steps : 0 < n
  width : 0 < w
  frac : ∀ i, a i ∈ Ioc (0:ℝ) 1
  ball : ∀ i : Fin n, node w i.val ∈ Ioc (0:ℝ) (1/2)
  product : ∀ i, a i * (min (c (node w i.val)) e - b) = r
  area : p < ∑ i : Fin n, w*(1-a i)

variable {b e R r p : ℝ}

theorem plan_of_margin (h : Window r b e) (hp : p < Q r b e) :
    Nonempty (Plan p b e r) := by
  obtain ⟨w,hw,n,hn,he,ha⟩ := mesh_exists h hp
  let d (i : Fin n) := min (c (node w i.val)) e - b
  have hu := u_maps h.idx
  have ht (i : Fin n) : node w i.val ∈ Ioc (0:ℝ) (u (b+r)) := by
    refine ⟨mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hw,?_⟩
    exact le_trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (show i.val+1 ≤ n from i.isLt)) hw.le) he.le
  have hb (i : Fin n) : node w i.val ∈ Ioc (0:ℝ) (1/2) :=
    ⟨(ht i).1,(ht i).2.trans hu.2.le⟩
  have hd (i : Fin n) : r ≤ d i := by
    have hi := c_strict.antitoneOn (Ioc_subset_Icc_self (hb i)) (Ioo_subset_Icc_self hu) (ht i).2
    rw [c_u (Ioo_subset_Icc_self h.idx)] at hi
    exact le_sub_iff_add_le'.mpr (le_min hi h.input.2.le)
  have hd' (i : Fin n) := h.pos.trans_le (hd i)
  refine ⟨n,w,(fun i => r/d i),hn,hw,
    (fun i => ⟨div_pos h.pos (hd' i),(div_le_one (hd' i)).mpr (hd i)⟩),hb,
    (fun i => div_mul_cancel₀ _ (hd' i).ne'),ha.trans_eq ?_⟩
  exact Finset.sum_congr rfl (fun i _ => congrArg (w*·) (gain_active (hd i)))

theorem plan (h : Window R b e) (hp : p < Q R b e) :
    ∃ r ∈ Ioo R (e-b), Nonempty (Plan p b e r) := by
  have ht := ((Q_cont h.left h.right).continuousAt (Ioo_mem_nhds h.pos h.width)).tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Ioi R))
  obtain ⟨r,hr,hp'⟩ :=
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT h.width)).and (ht.eventually (lt_mem_nhds hp))).exists
  exact ⟨r,hr,plan_of_margin ⟨h.left,h.right,h.pos.trans hr.1,hr.2⟩ hp'⟩

open Lean in
run_cmd do
  for n in #[``Plan, ``plan_of_margin, ``plan] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Mesh
end
