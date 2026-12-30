import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.AltKill
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.OrbitBridge
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.Thm3Support

/-! Orbit data for the reduction loop (Section V).

For `G ≤ Sym(α)` and a coordinate `y`, the data below depend only on the orbit `y^G`:
a representative `rep G y`, a coarsest block system `bsys G y` (a maximal subgroup of `G`
above the stabilizer of the representative, or `⊤` on fixed points), its degree
`deg G y = m`, its width `wid G y = b` (so `|y^G| = m b`), and the kernel `kerP G y` of the
block action, as a permutation group. `IsAltTop` says that the block action contains
`Alt(m)`.

We also define the simultaneous-top potential `potT` (the counterpart of `potH`), the orbit
mass `mu` used for the well-founded induction, and the facts that both potentials vanish on
fixed points. -/

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.OrbitalCodesBscConverse

open Equiv Real
open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α]

section Data

variable {G : Subgroup (Perm α)}

theorem orbitF_eq_of_mem {y z : α} (hz : z ∈ orbitF G y) : orbitF G z = orbitF G y := by
  obtain ⟨g, rfl⟩ := mem_orbitF.mp hz
  exact orbitF_smul g y

theorem mem_orbitF_comm {y z : α} (hz : z ∈ orbitF G y) : y ∈ orbitF G z := by
  rw [orbitF_eq_of_mem hz]; exact self_mem_orbitF G y

/-- A representative of the orbit of `y` (a function of the orbit). -/
noncomputable def rep (G : Subgroup (Perm α)) (y : α) : α :=
  @Classical.epsilon α ⟨y⟩ fun x => x ∈ orbitF G y

theorem rep_mem (y : α) : rep G y ∈ orbitF G y :=
  @Classical.epsilon_spec α (fun x => x ∈ orbitF G y) ⟨y, self_mem_orbitF G y⟩

theorem rep_eq_of_mem {y z : α} (hz : z ∈ orbitF G y) : rep G z = rep G y := by
  unfold rep; rw [orbitF_eq_of_mem hz]

theorem orbitF_rep (y : α) : orbitF G (rep G y) = orbitF G y := orbitF_eq_of_mem (rep_mem y)

/-- A coarsest block system at the point `x`. -/
noncomputable def bsysAt (G : Subgroup (Perm α)) (x : α) : Subgroup G :=
  if h : 2 ≤ (orbitF G x).card then Classical.choose (exists_coatom_pstab h) else ⊤

theorem pstab_le_bsysAt (x : α) : pstab G x ≤ bsysAt G x := by
  unfold bsysAt
  split_ifs with h
  · exact (Classical.choose_spec (exists_coatom_pstab h)).1
  · exact le_top

theorem isCoatom_bsysAt {x : α} (h : 2 ≤ (orbitF G x).card) : IsCoatom (bsysAt G x) := by
  unfold bsysAt
  rw [dif_pos h]
  exact (Classical.choose_spec (exists_coatom_pstab h)).2

/-- The block system of the orbit of `y`. -/
noncomputable def bsys (G : Subgroup (Perm α)) (y : α) : Subgroup G := bsysAt G (rep G y)

theorem bsys_eq_of_mem {y z : α} (hz : z ∈ orbitF G y) : bsys G z = bsys G y := by
  unfold bsys; rw [rep_eq_of_mem hz]

theorem pstab_le_bsys (y : α) : pstab G (rep G y) ≤ bsys G y := pstab_le_bsysAt _

theorem isCoatom_bsys {y : α} (h : 2 ≤ (orbitF G y).card) : IsCoatom (bsys G y) :=
  isCoatom_bsysAt (by rwa [orbitF_rep])

/-- Block degree `m`. -/
noncomputable def deg (G : Subgroup (Perm α)) (y : α) : ℕ := (bsys G y).index

/-- Block width `b`. -/
noncomputable def wid (G : Subgroup (Perm α)) (y : α) : ℕ := sz (bsys G y) (rep G y)

/-- The kernel of the block action, as a permutation group. -/
noncomputable def kerP (G : Subgroup (Perm α)) (y : α) : Subgroup (Perm α) := blockKer (bsys G y)

theorem deg_eq_of_mem {y z : α} (hz : z ∈ orbitF G y) : deg G z = deg G y := by
  unfold deg; rw [bsys_eq_of_mem hz]

theorem wid_eq_of_mem {y z : α} (hz : z ∈ orbitF G y) : wid G z = wid G y := by
  unfold wid; rw [bsys_eq_of_mem hz, rep_eq_of_mem hz]

theorem kerP_eq_of_mem {y z : α} (hz : z ∈ orbitF G y) : kerP G z = kerP G y := by
  unfold kerP; rw [bsys_eq_of_mem hz]

theorem card_orbitF_eq (y : α) : (orbitF G y).card = deg G y * wid G y := by
  rw [← orbitF_rep y]
  exact card_orbitF (pstab_le_bsys y)

theorem deg_pos (y : α) : 0 < deg G y := Subgroup.index_pos

theorem two_le_deg {y : α} (h : 2 ≤ (orbitF G y).card) : 2 ≤ deg G y := by
  have h1 : deg G y ≠ 1 := fun h1 =>
    (isCoatom_bsys h).1 (Subgroup.index_eq_one.mp h1)
  have h0 : deg G y ≠ 0 := Subgroup.index_ne_zero_of_finite
  omega

theorem wid_pos (y : α) : 0 < wid G y := by
  have := card_orbitF_eq (G := G) y
  have h1 : 0 < (orbitF G y).card := Finset.card_pos.mpr ⟨y, self_mem_orbitF G y⟩
  rcases Nat.eq_zero_or_pos (wid G y) with h | h
  · rw [h, mul_zero] at this; omega
  · exact h

theorem kerP_le (y : α) : kerP G y ≤ G := blockKer_le _

theorem relIndex_kerP (y : α) : (kerP G y).relIndex G = (bsys G y).normalCore.index :=
  relIndex_blockKer _

/-- The kernel orbit of a point of the orbit of `y` lies in its block. -/
theorem card_orbitF_kerP_le {y z : α} (hz : z ∈ orbitF G y) :
    (orbitF (kerP G y) z).card ≤ wid G y := by
  rw [← orbitF_rep y] at hz
  obtain ⟨g, rfl⟩ := mem_orbitF.mp hz
  exact card_orbitF_core_le (bsys G y) g

open Classical in
/-- The block action of `G` on the `m` blocks of the orbit of `y` contains `Alt(m)`. -/
def IsAltTop (A : Subgroup G) : Prop :=
  letI : Fintype (G ⧸ A) := Fintype.ofFinite _
  alternatingGroup (G ⧸ A) ≤ (MulAction.toPermHom G (G ⧸ A)).range

end Data

section Potentials

/-- The simultaneous-top potential of a group. -/
noncomputable def potT (S : ℕ) (G : Subgroup (Perm α)) : ℝ :=
  ∑ y : α, psiT S (orbitF G y).card

/-- Orbit mass, the measure for the well-founded induction. -/
noncomputable def mu (G : Subgroup (Perm α)) : ℕ := ∑ y : α, (orbitF G y).card

theorem potT_mono {S : ℕ} (hS : 2 ≤ S) {H G : Subgroup (Perm α)} (hHG : H ≤ G) :
    potT S H ≤ potT S G :=
  Finset.sum_le_sum fun y _ => psiT_mono hS (Finset.card_le_card (orbitF_mono hHG y))

theorem mu_lt {H G : Subgroup (Perm α)} (hHG : H ≤ G) {x : α}
    (hx : (orbitF H x).card < (orbitF G x).card) : mu H < mu G :=
  Finset.sum_lt_sum (fun y _ => Finset.card_le_card (orbitF_mono hHG y)) ⟨x, Finset.mem_univ _, hx⟩

/-- **A simultaneous-top step pays for itself.** If every coordinate of `Ω` has a `G`-orbit of
size at least `m ≥ S` and a `K`-orbit of size `u'` with `u'^2 < m`, then
`Φ_T(K) + |Ω| / log₂ m ≤ Φ_T(G)`. -/
theorem potT_step {S : ℕ} (hS : 2 ≤ S) {K G : Subgroup (Perm α)} (hKG : K ≤ G) (Ω : Finset α)
    {m : ℕ} (hSm : S ≤ m)
    (h : ∀ z ∈ Ω, m ≤ (orbitF G z).card ∧ (orbitF K z).card ^ 2 < m) :
    potT S K + Ω.card / logb 2 m ≤ potT S G := by
  unfold potT
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Ω),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Ω)
      (fun y => psiT S (orbitF G y).card)]
  have hfO : Finset.univ.filter (· ∈ Ω) = Ω := by ext; simp
  rw [hfO]
  have hin : ∑ y ∈ Ω, psiT S (orbitF K y).card + Ω.card / logb 2 m ≤
      ∑ y ∈ Ω, psiT S (orbitF G y).card := by
    have : (Ω.card : ℝ) / logb 2 m = ∑ _y ∈ Ω, 1 / logb 2 (m : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [this, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun y hy => psiT_step hS hSm (h y hy).1 (h y hy).2
  have hout : ∑ y ∈ Finset.univ.filter (· ∉ Ω), psiT S (orbitF K y).card ≤
      ∑ y ∈ Finset.univ.filter (· ∉ Ω), psiT S (orbitF G y).card :=
    Finset.sum_le_sum fun y _ => psiT_mono hS (Finset.card_le_card (orbitF_mono hKG y))
  linarith

theorem psiH_of_lt {S u : ℕ} (hu : u < S) : psiH S u = 0 := by
  unfold psiH
  refine Finset.sum_eq_zero fun k _ => if_neg ?_
  have : S ≤ S * 2 ^ k := Nat.le_mul_of_pos_right S (by positivity)
  omega

theorem psiT_of_lt {S u : ℕ} (hS : 1 ≤ S) (hu : u < S) : psiT S u = 0 := by
  unfold psiT
  refine Finset.sum_eq_zero fun k _ => if_neg ?_
  have : S ≤ S ^ 2 ^ k := Nat.le_self_pow (by positivity) S
  omega

theorem psiH_nonneg (S u : ℕ) (hS : 1024 ≤ S) : 0 ≤ psiH S u := by
  unfold psiH
  refine Finset.sum_nonneg fun k _ => ?_
  split_ifs
  · apply chargeF_nonneg
    exact_mod_cast (show 1 ≤ S * 2 ^ k from Nat.one_le_iff_ne_zero.mpr (by positivity))
  · exact le_rfl

theorem psiT_nonneg (S u : ℕ) (hS : 2 ≤ S) : 0 ≤ psiT S u := by
  unfold psiT
  have hL : 0 < logb 2 (S : ℝ) := logb_pos (by norm_num) (by exact_mod_cast hS)
  refine Finset.sum_nonneg fun k _ => ?_
  split_ifs
  · positivity
  · exact le_rfl

theorem potH_nonneg {S : ℕ} (hS : 1024 ≤ S) (G : Subgroup (Perm α)) : 0 ≤ potH S G :=
  Finset.sum_nonneg fun y _ => psiH_nonneg S _ hS

theorem potT_nonneg {S : ℕ} (hS : 2 ≤ S) (G : Subgroup (Perm α)) : 0 ≤ potT S G :=
  Finset.sum_nonneg fun y _ => psiT_nonneg S _ hS

theorem orbitF_eq_singleton_of_outsideFix {A : Finset α} {G : Subgroup (Perm α)}
    (hGA : G ≤ outsideFix A) {y : α} (hy : y ∉ A) : orbitF G y = {y} := by
  ext z
  rw [mem_orbitF, Finset.mem_singleton]
  constructor
  · rintro ⟨g, rfl⟩; exact hGA g.2 y hy
  · rintro rfl; exact ⟨1, rfl⟩

/-- Total halving potential on a support `A`: at most `|A| · 7 log₂ S / S^{1/3}`. -/
theorem potH_le_support {S : ℕ} (hS : 1024 ≤ S) {A : Finset α} {G : Subgroup (Perm α)}
    (hGA : G ≤ outsideFix A) :
    potH S G ≤ A.card * (7 * logb 2 S / (S : ℝ) ^ ((1 : ℝ) / 3)) := by
  unfold potH
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ A)]
  have hfA : Finset.univ.filter (· ∈ A) = A := by ext; simp
  rw [hfA]
  have h0 : ∑ y ∈ Finset.univ.filter (· ∉ A), psiH S (orbitF G y).card = 0 := by
    refine Finset.sum_eq_zero fun y hy => ?_
    rw [orbitF_eq_singleton_of_outsideFix hGA (Finset.mem_filter.mp hy).2,
      Finset.card_singleton]
    exact psiH_of_lt (by omega)
  rw [h0, add_zero]
  calc ∑ y ∈ A, psiH S (orbitF G y).card ≤ ∑ _y ∈ A, 7 * logb 2 S / (S : ℝ) ^ ((1 : ℝ) / 3) :=
        Finset.sum_le_sum fun y _ => psiH_le hS _
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Total simultaneous-top potential on a support `A`: at most `|A| · 2 / log₂ S`. -/
theorem potT_le_support {S : ℕ} (hS : 2 ≤ S) {A : Finset α} {G : Subgroup (Perm α)}
    (hGA : G ≤ outsideFix A) : potT S G ≤ A.card * (2 / logb 2 S) := by
  unfold potT
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ A)]
  have hfA : Finset.univ.filter (· ∈ A) = A := by ext; simp
  rw [hfA]
  have h0 : ∑ y ∈ Finset.univ.filter (· ∉ A), psiT S (orbitF G y).card = 0 := by
    refine Finset.sum_eq_zero fun y hy => ?_
    rw [orbitF_eq_singleton_of_outsideFix hGA (Finset.mem_filter.mp hy).2,
      Finset.card_singleton]
    exact psiT_of_lt (by omega) (by omega)
  rw [h0, add_zero]
  calc ∑ y ∈ A, psiT S (orbitF G y).card ≤ ∑ _y ∈ A, 2 / logb 2 (S : ℝ) :=
        Finset.sum_le_sum fun y _ => psiT_le hS _
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end Potentials

end InfoTheory.PaperProofs.OrbitalCodesBscConverse
