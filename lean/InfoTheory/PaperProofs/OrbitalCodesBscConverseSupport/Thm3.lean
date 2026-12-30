import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.Thm3Solvable
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.Thm3Lifts
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.Thm3Count
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.Prop1

/-! **Theorem 3, small-`p` form** (Remark 2 (i)): bounded coordinate orbits.

For every `p ∈ (0, 1/2]`, `s ≥ 0` and `c > 0` there is `C₁(s, c, p)` such that every
`G ≤ Sym(α)` whose coordinate orbits have at most `s` points, and every word `v` with
`P_c(vG) ≥ c`, satisfy `log₂ |vG| ≤ |α| (1 - δ/2) + C₁` with `δ = 1/160`.

Proof (`thm3_core`, then `thm3_small`). Take a chief series of `G`. `J` is the set of nonabelian
chief factors `M/L` not absorbed by the kernel `W` of `G` on `vG`; `Ω_j` is the set of
coordinates whose orbit is marked by `j`. Each coordinate is marked at most `s!` times
(`card_marks_le_index`), each `Ω_j` is nonempty and carries a lift `h_j` that moves `v` and
acts trivially on the unmarked orbits (`exists_lift`), and a disjoint family of marked sets of
size at most `D` has at most `K₀` members by the product bound (`succ_orb_le_of_lifts`).
Hence `D |J| ≤ s! n + D s! D K₀` (`card_le_of_marks`). The subgroup `H₀` centralizing the
factors in `J` has index at most `((s!)!)^{|J|}` (`index_CK_le`, `factorCard_le_index`) and
the same orbit code as a solvable subgroup (`exists_solvable_orb_superset`), to which
Proposition 1 applies. -/

namespace InfoTheory.PaperProofs.OrbitalCodesBscConverse

open Equiv Real

universe u

section Core

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- The group-theoretic core of Theorem 3: a count `k` of nonabelian chief factors, controlled
by the marking argument, and a solvable subgroup `L₀` with `|vG| ≤ ((s!)!)^k |vL₀|`. -/
theorem thm3_core (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp : p ≤ 1/2) (s D K₀ : ℕ)
    (G : Subgroup (Perm α)) (v : α → Bool)
    (hs : ∀ i : α, Nat.card (MulAction.orbit G i) ≤ s)
    (hK : ∀ k : ℕ, succ p hp0 hp1 α (orb v G) ≤ (1 - p ^ D) ^ k → k ≤ K₀) :
    ∃ k : ℕ, D * k ≤ s.factorial * Fintype.card α + D * (s.factorial * (D * K₀)) ∧
      ∃ L₀ : Subgroup (Perm α), Group.IsSolvable L₀ ∧
        (orb v G).card ≤ s.factorial.factorial ^ k * (orb v L₀).card := by
  classical
  obtain ⟨cs⟩ := exists_chiefSeries (F := G)
  let J := (Finset.range cs.len).filter (fun j => ¬ ⁅cs.f (j + 1), cs.f (j + 1)⁆ ≤ cs.f j ∧
    ¬ cs.f (j + 1) ≤ cs.f j ⊔ codeKerAll G v)
  have hJlt : ∀ {j}, j ∈ J → j < cs.len :=
    fun hj => Finset.mem_range.mp (Finset.mem_filter.mp hj).1
  have hJna : ∀ {j}, j ∈ J → ¬ ⁅cs.f (j + 1), cs.f (j + 1)⁆ ≤ cs.f j :=
    fun hj => (Finset.mem_filter.mp hj).2.1
  have hJW : ∀ {j}, j ∈ J → ¬ cs.f (j + 1) ≤ cs.f j ⊔ codeKerAll G v :=
    fun hj => (Finset.mem_filter.mp hj).2.2
  let Ω : ℕ → Finset α := fun j =>
    Finset.univ.filter (fun i => ¬ cs.f (j + 1) ≤ cs.f j ⊔ codeKer G v i)
  have hmemΩ : ∀ j i, i ∈ Ω j ↔ ¬ cs.f (j + 1) ≤ cs.f j ⊔ codeKer G v i := by
    intro j i
    simp [Ω]
  have hlift : ∀ j ∈ J, ∃ h : G, (∀ i, cs.f (j + 1) ≤ cs.f j ⊔ codeKer G v i →
      h ∈ codeKer G v i) ∧ v ∘ (h : Perm α) ≠ v :=
    fun j hj => exists_lift (cs.step j (hJlt hj)) (hJna hj) (hJW hj)
  let hel : ℕ → G := fun j => if hj : j ∈ J then (hlift j hj).choose else 1
  have hel_spec : ∀ j ∈ J, (∀ i, cs.f (j + 1) ≤ cs.f j ⊔ codeKer G v i →
      hel j ∈ codeKer G v i) ∧ v ∘ (hel j : Perm α) ≠ v := by
    intro j hj
    simp only [hel, dif_pos hj]
    exact (hlift j hj).choose_spec
  have hΩinv : ∀ j (b : G) x, (b : Perm α) x ∈ Ω j ↔ x ∈ Ω j := by
    intro j b x
    rw [hmemΩ, hmemΩ, codeKer_smul]
  have hfix : ∀ j ∈ J, ∀ x ∉ Ω j, ∀ g ∈ G, v (g ((hel j : Perm α) x)) = v (g x) := by
    intro j hj x hx g hg
    have hx' : cs.f (j + 1) ≤ cs.f j ⊔ codeKer G v x := by
      by_contra h
      exact hx ((hmemΩ j x).mpr h)
    exact codeKer_apply ((hel_spec j hj).1 x hx') ⟨g, hg⟩
  have hne : ∀ j ∈ J, (Ω j).Nonempty := by
    intro j hj
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty] at hc
    apply (hel_spec j hj).2
    funext x
    have := hfix j hj x (by rw [hc]; exact Finset.notMem_empty x) 1 G.one_mem
    simpa using this
  have hμ : ∀ i : α, (J.filter (fun j => i ∈ Ω j)).card ≤ s.factorial := by
    intro i
    calc (J.filter (fun j => i ∈ Ω j)).card
        ≤ ((Finset.range cs.len).filter
            (fun j => ¬ cs.f (j + 1) ≤ cs.f j ⊔ codeKer G v i)).card := by
          apply Finset.card_le_card
          intro j hj
          rw [Finset.mem_filter] at hj ⊢
          exact ⟨(Finset.mem_filter.mp hj.1).1, (hmemΩ j i).mp hj.2⟩
      _ ≤ (codeKer G v i).index := card_marks_le_index cs _
      _ ≤ (Nat.card (MulAction.orbit G i)).factorial := index_codeKer_le i
      _ ≤ s.factorial := Nat.factorial_le (hs i)
  have hKT : ∀ T ⊆ J, (T : Set ℕ).PairwiseDisjoint Ω → (∀ t ∈ T, (Ω t).card ≤ D) →
      T.card ≤ K₀ := by
    intro T hTJ hdisj hsmall
    apply hK
    exact succ_orb_le_of_lifts p hp0 hp1 hp v T (fun j => (hel j : Perm α)) Ω D
      (fun t _ => (hel t).2) (fun t x => hΩinv t (hel t) x)
      (fun t ht => hfix t (hTJ ht)) (fun t ht => (hel_spec t (hTJ ht)).2) hdisj hsmall
  have hcount := card_le_of_marks J Ω s.factorial D K₀ hne hμ hKT
  let CKJ : J → Subgroup G := fun j => CK (cs.f j) (cs.f (j + 1)) (cs.step j (hJlt j.2)).normL
  let H₀ : Subgroup G := ⨅ j, CKJ j
  have hCKJ : ∀ j : J, (CKJ j).index ≤ s.factorial.factorial := by
    intro j
    obtain ⟨i, hi⟩ := hne j j.2
    have hinf := inf_le_of_marked (cs.step j (hJlt j.2)) (codeKer_normal i) ((hmemΩ j i).mp hi)
    calc (CKJ j).index
        ≤ (factorCard (cs.f j) (cs.f (j + 1)) (cs.step j (hJlt j.2)).normL).factorial :=
          index_CK_le _ _ _ (cs.step j (hJlt j.2)).normM
      _ ≤ s.factorial.factorial := Nat.factorial_le ((factorCard_le_index _ hinf).trans
          ((index_codeKer_le i).trans (Nat.factorial_le (hs i))))
  have hH₀idx : H₀.index ≤ s.factorial.factorial ^ J.card := by
    calc H₀.index ≤ ∏ j : J, (CKJ j).index := Subgroup.index_iInf_le CKJ
      _ ≤ ∏ _j : J, s.factorial.factorial := Finset.prod_le_prod (fun j _ => hCKJ j)
      _ = s.factorial.factorial ^ J.card := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  have hH₀ : ∀ (j : ℕ) (hj : j < cs.len), ¬ ⁅cs.f (j + 1), cs.f (j + 1)⁆ ≤ cs.f j →
      ¬ cs.f (j + 1) ≤ cs.f j ⊔ codeKerAll G v →
        H₀ ≤ CK (cs.f j) (cs.f (j + 1)) (cs.step j hj).normL := by
    intro j hj hna hm
    have hjJ : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hna, hm⟩
    exact iInf_le CKJ ⟨j, hjJ⟩
  obtain ⟨L₀, hL₀, hsub⟩ := exists_solvable_orb_superset cs H₀ hH₀
  refine ⟨J.card, hcount, L₀, hL₀, ?_⟩
  have hle : H₀.map G.subtype ≤ G := Subgroup.map_subtype_le H₀
  have hrel : (H₀.map G.subtype).relIndex G = H₀.index := by
    unfold Subgroup.relIndex Subgroup.subgroupOf
    rw [Subgroup.comap_map_eq_self_of_injective G.subtype_injective]
  calc (orb v G).card ≤ (H₀.map G.subtype).relIndex G * (orb v (H₀.map G.subtype)).card :=
        card_orb_le_relIndex_mul v hle
    _ ≤ s.factorial.factorial ^ J.card * (orb v L₀).card := by
        rw [hrel]
        exact Nat.mul_le_mul hH₀idx (Finset.card_le_card hsub)

end Core

/-- **Theorem 3 (small-`p` form).** Bounded coordinate orbits: for every `p ∈ (0, 1/2]`,
every `s` and every `c > 0` there is `C₁` with
`P_c(vG) ≥ c ⟹ log₂ |vG| ≤ n (1 - 1/320) + C₁` whenever every coordinate orbit of
`G ≤ Sym(α)` has at most `s` points (`n = |α|`), given the published bounds of Dixon and
Pálfy–Wolf. -/
theorem thm3_small (hD : DixonSolvableBound.{u}) (hP : PalfyPrimitiveBound.{u})
    (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (hp : p ≤ 1/2) (s : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ C₁ : ℝ, ∀ (α : Type u) [Fintype α] [DecidableEq α] (G : Subgroup (Perm α))
      (v : α → Bool), (∀ i : α, Nat.card (MulAction.orbit G i) ≤ s) →
      c ≤ succ p hp0.le hp1 α (orb v G) →
      logb 2 ((orb v G).card : ℝ) ≤ Fintype.card α * (1 - 1 / 160 / 2) + C₁ := by
  set μ : ℕ := s.factorial with hμdef
  set lam : ℝ := logb 2 (s.factorial.factorial : ℝ) with hlamdef
  have hΛ1 : (1 : ℝ) ≤ s.factorial.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hlam : 0 ≤ lam := Real.logb_nonneg (by norm_num) hΛ1
  set δ : ℝ := 1 / 160 with hδdef
  have hδ : 0 < δ := by norm_num [hδdef]
  set D : ℕ := ⌈2 * μ * lam / δ⌉₊ + 1 with hDdef
  set K₀ : ℕ := ⌊1 / (c * p ^ D)⌋₊ with hK₀def
  refine ⟨μ * D * K₀ * lam, ?_⟩
  intro α _ _ G v hs hsucc
  have hpD0 : 0 < p ^ D := pow_pos hp0 D
  have hK : ∀ k : ℕ, succ p hp0.le hp1 α (orb v G) ≤ (1 - p ^ D) ^ k → k ≤ K₀ := by
    intro k hk
    have h1 := mul_le_inv_of_le_pow hc hpD0.le (pow_le_one₀ hp0.le hp1) (hsucc.trans hk)
    rw [le_div_iff₀ hc] at h1
    apply Nat.le_floor
    rw [le_div_iff₀ (by positivity)]
    linarith [show (k : ℝ) * (c * p ^ D) = k * p ^ D * c by ring]
  obtain ⟨k, hcount, L₀, hL₀, hcard⟩ := thm3_core p hp0.le hp1 hp s D K₀ G v hs hK
  have h1 := prop1 hD hP L₀ v
  have hpos : (0 : ℝ) < (orb v L₀).card := by exact_mod_cast (orb_nonempty v L₀).card_pos
  have hposG : (0 : ℝ) < (orb v G).card := by exact_mod_cast (orb_nonempty v G).card_pos
  have hΛpos : (0 : ℝ) < s.factorial.factorial := by linarith
  have hcard' : ((orb v G).card : ℝ) ≤ (s.factorial.factorial : ℝ) ^ k * (orb v L₀).card := by
    exact_mod_cast hcard
  have hlog : logb 2 ((orb v G).card : ℝ) ≤ k * lam + logb 2 ((orb v L₀).card : ℝ) := by
    calc logb 2 ((orb v G).card : ℝ)
        ≤ logb 2 ((s.factorial.factorial : ℝ) ^ k * (orb v L₀).card) :=
          Real.logb_le_logb_of_le (by norm_num) hposG hcard'
      _ = k * lam + logb 2 ((orb v L₀).card : ℝ) := by
          rw [Real.logb_mul (by positivity) hpos.ne', Real.logb_pow]
  have hDpos : (0 : ℝ) < D := by positivity
  have hDδ : 2 * μ * lam ≤ D * δ := by
    have h2 : 2 * μ * lam / δ ≤ D := by
      calc 2 * μ * lam / δ ≤ ⌈2 * μ * lam / δ⌉₊ := Nat.le_ceil _
        _ ≤ D := by rw [hDdef]; push_cast; linarith
    rwa [div_le_iff₀ hδ] at h2
  have hc' : (D : ℝ) * k ≤ μ * Fintype.card α + D * (μ * (D * K₀)) := by exact_mod_cast hcount
  have hn : (0 : ℝ) ≤ Fintype.card α := Nat.cast_nonneg _
  have hμ0 : (0 : ℝ) ≤ μ := Nat.cast_nonneg _
  have key : (D : ℝ) * (k * lam) ≤ D * (Fintype.card α * (δ / 2) + μ * D * K₀ * lam) := by
    calc (D : ℝ) * (k * lam) = (D * k) * lam := by ring
      _ ≤ (μ * Fintype.card α + D * (μ * (D * K₀))) * lam := mul_le_mul_of_nonneg_right hc' hlam
      _ = (μ * lam) * Fintype.card α + D * (μ * D * K₀ * lam) := by ring
      _ ≤ (D * δ / 2) * Fintype.card α + D * (μ * D * K₀ * lam) := by
          have h2 : (μ : ℝ) * lam ≤ D * δ / 2 := by
            rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
            calc (μ : ℝ) * lam * 2 = 2 * μ * lam := by ring
              _ ≤ D * δ := hDδ
          exact add_le_add (mul_le_mul_of_nonneg_right h2 hn) le_rfl
      _ = D * (Fintype.card α * (δ / 2) + μ * D * K₀ * lam) := by ring
  have hk := le_of_mul_le_mul_left key hDpos
  have hδ2 : (1 : ℝ) / 160 / 2 = δ / 2 := by rw [hδdef]
  rw [hδ2]
  calc logb 2 ((orb v G).card : ℝ) ≤ k * lam + logb 2 ((orb v L₀).card : ℝ) := hlog
    _ ≤ (Fintype.card α * (δ / 2) + μ * D * K₀ * lam) + Fintype.card α * (1 - δ) := by
        have : logb 2 ((orb v L₀).card : ℝ) ≤ Fintype.card α * (1 - δ) := h1
        linarith
    _ = Fintype.card α * (1 - δ / 2) + μ * D * K₀ * lam := by ring

end InfoTheory.PaperProofs.OrbitalCodesBscConverse
