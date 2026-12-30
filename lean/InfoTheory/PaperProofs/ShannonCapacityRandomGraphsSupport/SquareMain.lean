import InfoTheory.PaperProofs.ShannonCapacityRandomGraphsSupport.Square
import InfoTheory.PaperProofs.ShannonCapacityRandomGraphsSupport.Regular
import InfoTheory.PaperProofs.ShannonCapacityRandomGraphsSupport.IndepLower

/-!
# The strong square of `G(n,1/2)`: leading constant and stability
-/

open scoped BigOperators
open Filter InfoTheory InfoTheory.Known

namespace InfoTheory.PaperProofs.ShannonCapacityRandomGraphs

/-- Fibers over a cover are small. -/
lemma pair_card_le {n : ℕ} {G : SimpleGraph (Fin n)} {E : Finset (Fin n × Fin n)}
    (hE : PairIndep G E) {R C : Finset (Fin n)} (hcover : ∀ x ∈ E, x.1 ∈ R ∨ x.2 ∈ C) {L : ℝ}
    (hL : 0 ≤ L) (hR : (R.card : ℝ) ≤ 40 * L) (hC : (C.card : ℝ) ≤ 40 * L)
    (hα : ∀ A : Finset (Fin n), IsIndepSet G A → (A.card : ℝ) ≤ 3 * L) :
    (E.card : ℝ) ≤ 240 * L ^ 2 := by
  classical
  have h1 : ∀ v, ((E.filter fun x => x.1 = v).card : ℝ) ≤ 3 * L := by
    intro v
    have hinj : ((E.filter fun x => x.1 = v).image Prod.snd).card =
        (E.filter fun x => x.1 = v).card := by
      refine Finset.card_image_of_injOn fun x hx y hy hxy => Prod.ext ?_ hxy
      exact (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2.trans
        (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2.symm
    rw [← hinj]
    refine hα _ fun c hc c' hc' hadj => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hc'
    obtain ⟨hx, hx'⟩ := Finset.mem_filter.1 hx
    obtain ⟨hy, hy'⟩ := Finset.mem_filter.1 hy
    exact hE x hx y hy (fun h => hadj.ne (by rw [h])) (Or.inl (hx'.trans hy'.symm)) (Or.inr hadj)
  have h2 : ∀ v, ((E.filter fun x => x.2 = v).card : ℝ) ≤ 3 * L := by
    intro v
    have hinj : ((E.filter fun x => x.2 = v).image Prod.fst).card =
        (E.filter fun x => x.2 = v).card := by
      refine Finset.card_image_of_injOn fun x hx y hy hxy => Prod.ext hxy ?_
      exact (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2.trans
        (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2.symm
    rw [← hinj]
    refine hα _ fun c hc c' hc' hadj => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hc'
    obtain ⟨hx, hx'⟩ := Finset.mem_filter.1 hx
    obtain ⟨hy, hy'⟩ := Finset.mem_filter.1 hy
    exact hE x hx y hy (fun h => hadj.ne (by rw [h])) (Or.inr hadj) (Or.inl (hx'.trans hy'.symm))
  have h3 : E ⊆ (R.biUnion fun v => E.filter fun x => x.1 = v) ∪
      C.biUnion fun v => E.filter fun x => x.2 = v := by
    intro x hx
    rcases hcover x hx with h | h
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨_, h, Finset.mem_filter.2 ⟨hx, rfl⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_, h, Finset.mem_filter.2 ⟨hx, rfl⟩⟩)
  have h4 : (E.card : ℝ) ≤ ∑ v ∈ R, ((E.filter fun x => x.1 = v).card : ℝ) +
      ∑ v ∈ C, ((E.filter fun x => x.2 = v).card : ℝ) := by
    have := (Finset.card_le_card h3).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le))
    exact_mod_cast this
  have h5 := Finset.sum_le_card_nsmul R _ (3 * L) fun v _ => h1 v
  have h6 := Finset.sum_le_card_nsmul C _ (3 * L) fun v _ => h2 v
  rw [nsmul_eq_mul] at h5 h6
  nlinarith

/-- One of many disjoint multiplicity bands contains few words. -/
lemma exists_band {β : Type*} [DecidableEq β] (E : Finset β) (D1 D2 : β → ℝ) (z : ℕ → ℝ)
    (hz : Antitone z) {J : ℕ} {a T L : ℝ} (hL : 0 < L) (hE : (E.card : ℝ) ≤ T)
    (hJ : 2 * T < J * (a * L ^ 2)) :
    ∃ j < J, ((E.filter fun x => (z (j + 1) * L < D1 x ∧ D1 x ≤ z j * L) ∨
      (z (j + 1) * L < D2 x ∧ D2 x ≤ z j * L)).card : ℝ) ≤ a * L ^ 2 := by
  classical
  by_contra! hcon
  have hone : ∀ (D : β → ℝ), ∑ j ∈ Finset.range J,
      ((E.filter fun x => z (j + 1) * L < D x ∧ D x ≤ z j * L).card : ℝ) ≤ E.card := by
    intro D
    have hd : ∀ i ∈ Finset.range J, ∀ j ∈ Finset.range J, i ≠ j →
        Disjoint (E.filter fun x => z (i + 1) * L < D x ∧ D x ≤ z i * L)
          (E.filter fun x => z (j + 1) * L < D x ∧ D x ≤ z j * L) := by
      have key : ∀ i j, i < j → ∀ x, ¬ ((z (i + 1) * L < D x ∧ D x ≤ z i * L) ∧
          (z (j + 1) * L < D x ∧ D x ≤ z j * L)) := by
        rintro i j hij x ⟨⟨h1, -⟩, ⟨-, h2⟩⟩
        have := mul_le_mul_of_nonneg_right (hz hij) hL.le
        have h3 : z j * L ≤ z (i + 1) * L := this
        linarith
      intro i _ j _ hij
      refine Finset.disjoint_left.2 fun x hx hy => ?_
      have hx' := (Finset.mem_filter.1 hx).2
      have hy' := (Finset.mem_filter.1 hy).2
      rcases lt_or_gt_of_ne hij with h | h
      · exact key i j h x ⟨hx', hy'⟩
      · exact key j i h x ⟨hy', hx'⟩
    have h1 : ((Finset.range J).biUnion fun j =>
        E.filter fun x => z (j + 1) * L < D x ∧ D x ≤ z j * L).card ≤ E.card :=
      Finset.card_le_card (Finset.biUnion_subset.2 fun _ _ => Finset.filter_subset _ _)
    rw [Finset.card_biUnion hd] at h1
    exact_mod_cast h1
  have h1 : (J : ℝ) * (a * L ^ 2) ≤ ∑ j ∈ Finset.range J,
      ((E.filter fun x => (z (j + 1) * L < D1 x ∧ D1 x ≤ z j * L) ∨
        (z (j + 1) * L < D2 x ∧ D2 x ≤ z j * L)).card : ℝ) := by
    have := Finset.card_nsmul_le_sum (Finset.range J) _ (a * L ^ 2)
      fun j hj => (hcon j (Finset.mem_range.1 hj)).le
    rwa [Finset.card_range, nsmul_eq_mul] at this
  have h2 : ∑ j ∈ Finset.range J,
      ((E.filter fun x => (z (j + 1) * L < D1 x ∧ D1 x ≤ z j * L) ∨
        (z (j + 1) * L < D2 x ∧ D2 x ≤ z j * L)).card : ℝ) ≤
      ∑ j ∈ Finset.range J, (((E.filter fun x => z (j + 1) * L < D1 x ∧ D1 x ≤ z j * L).card : ℝ) +
        (E.filter fun x => z (j + 1) * L < D2 x ∧ D2 x ≤ z j * L).card) := by
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.filter_or]
    exact_mod_cast Finset.card_union_le _ _
  rw [Finset.sum_add_distrib] at h2
  have := hone D1
  have := hone D2
  linarith

/-- Letters of high multiplicity are few. -/
lemma card_heavy_le {n : ℕ} (E : Finset (Fin n × Fin n)) (φ : Fin n × Fin n → Fin n) {T w : ℝ}
    (hw : 0 < w) (hE : (E.card : ℝ) ≤ T) :
    ((Finset.univ.filter fun v => w < ((E.filter fun x => φ x = v).card : ℝ)).card : ℝ) ≤ T / w := by
  classical
  rw [le_div_iff₀ hw]
  set Hv := Finset.univ.filter fun v => w < ((E.filter fun x => φ x = v).card : ℝ) with hHv
  have h1 := Finset.card_nsmul_le_sum Hv (fun v => ((E.filter fun x => φ x = v).card : ℝ)) w
    fun v hv => (Finset.mem_filter.1 hv).2.le
  rw [nsmul_eq_mul] at h1
  have h2 : ∑ v ∈ Hv, ((E.filter fun x => φ x = v).card : ℝ) ≤ E.card := by
    have h3 : ∑ v ∈ Hv, (E.filter fun x => φ x = v).card ≤
        ∑ v, (E.filter fun x => φ x = v).card :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [← Finset.card_eq_sum_card_fiberwise fun x _ => Finset.mem_coe.2 (Finset.mem_univ _)] at h3
    exact_mod_cast h3
  linarith

/-- Error bookkeeping for the master bound. -/
lemma master_numerics {a L Q : ℝ} (ha : 0 < a) (ha4 : a < 1 / 4) (hL : 1 ≤ L) (h7 : 7 ≤ L * a)
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ (2 + 2 * a) * L + 1) :
    Q ^ 2 + 2 * (Q * (a * L) + 3 * a * L ^ 2) + a * L ^ 2 ≤ (4 + 22 * a) * L ^ 2 ∧
      Q * (a * L) + 3 * a * L ^ 2 + a * L ^ 2 ≤ 8 * a * L ^ 2 := by
  have hL0 : 0 < L := by linarith
  have h1 : Q * (a * L) ≤ ((2 + 2 * a) * L + 1) * (a * L) :=
    mul_le_mul_of_nonneg_right hQ (by positivity)
  have h2 : Q ^ 2 ≤ ((2 + 2 * a) * L + 1) ^ 2 := pow_le_pow_left₀ hQ0 hQ 2
  have h3 : a * a * L ^ 2 ≤ a * (1 / 4) * L ^ 2 := by gcongr
  have h4 : 7 * L ≤ L * a * L := mul_le_mul_of_nonneg_right h7 hL0.le
  have h5 : a * L ≤ 1 / 4 * L := by gcongr
  constructor
  · calc _ ≤ ((2 + 2 * a) * L + 1) ^ 2 + 2 * (((2 + 2 * a) * L + 1) * (a * L) + 3 * a * L ^ 2) +
          a * L ^ 2 := by linarith
      _ = 4 * L ^ 2 + 19 * (L * a * L) + 8 * (a * a * L ^ 2) + 4 * L + 6 * (a * L) + 1 := by ring
      _ ≤ 4 * L ^ 2 + 22 * (L * a * L) := by
          have : a * (1 / 4) * L ^ 2 = 1 / 4 * (L * a * L) := by ring
          linarith
      _ = _ := by ring
  · calc _ ≤ ((2 + 2 * a) * L + 1) * (a * L) + 3 * a * L ^ 2 + a * L ^ 2 := by linarith
      _ = 6 * (L * a * L) + 2 * (a * a * L ^ 2) + a * L := by ring
      _ ≤ 8 * (L * a * L) := by
          have : a * (1 / 4) * L ^ 2 = 1 / 4 * (L * a * L) := by ring
          linarith
      _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- **Master bound for the strong square.** Up to an error `22 a L²`, the size of an independent
code is at most `4 L² - I J`, where `I` and `J` control the words outside `O(L)` columns and
rows. -/
theorem square_master {a : ℝ} (ha : 0 < a) (ha4 : a < 1 / 4) :
    ∃ M : ℝ, 0 < M ∧ Whp half (fun n G => ∀ E : Finset (Fin n × Fin n), PairIndep G E →
      ∃ (R C : Finset (Fin n)) (I J : ℕ), (R.card : ℝ) ≤ M * lg n ∧ (C.card : ℝ) ≤ M * lg n ∧
        (E.card : ℝ) ≤ (4 + 22 * a) * lg n ^ 2 - I * J ∧
        ((E.filter fun x => x.2 ∉ C).card : ℝ) ≤ 3 * lg n * I + 8 * a * lg n ^ 2 ∧
        ((E.filter fun x => x.1 ∉ R).card : ℝ) ≤ 3 * lg n * J + 8 * a * lg n ^ 2) := by
  classical
  -- constants, chosen before the graph
  have hB : ∀ M : ℝ, ∃ B : ℕ, 0 < M → 1 ≤ B ∧ Whp half (fun n G => ∀ S : Finset (Fin n),
      (S.card : ℝ) ≤ M * lg n → ∃ Q : ℕ, (Q : ℝ) ≤ (2 + a) * lg n ∧ CliquePartition G S Q B) := by
    intro M
    by_cases hM : 0 < M
    · obtain ⟨B, h⟩ := clique_partition_whp hM ha (by linarith)
      exact ⟨B, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hM⟩
  choose Bf hBf using hB
  have hδ : ∀ M : ℝ, ∃ δ : ℝ, ∃ t : ℕ, 0 < M → 0 < δ ∧ 4 * (M + 1) < a ^ 2 * t ∧
      (3 + M) * (6 * t * δ / a) ≤ a ^ 2 / 4 := by
    intro M
    by_cases hM : 0 < M
    · obtain ⟨δ, h1, t, h2⟩ := exists_trim_const ha hM
      exact ⟨δ, t, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, 0, fun h => absurd h hM⟩
  choose δf tf hδf using hδ
  let Mz : ℝ → ℝ := fun z => 40 + 240 / z
  let z : ℕ → ℝ := fun j => Nat.rec (1 : ℝ) (fun _ y => min y (δf (Mz y))) j
  have hzs : ∀ j, z (j + 1) = min (z j) (δf (Mz (z j))) := fun j => rfl
  have hMzpos : ∀ y, 0 < y → 0 < Mz y := fun y hy => by simp only [Mz]; positivity
  have hzpos : ∀ j, 0 < z j := by
    intro j
    induction j with
    | zero => exact one_pos
    | succ j ih => rw [hzs]; exact lt_min ih (hδf _ (hMzpos _ ih)).1
  have hzanti : Antitone z := antitone_nat_of_succ_le fun j => by rw [hzs]; exact min_le_left _ _
  obtain ⟨Jm, hJm⟩ := exists_nat_gt (480 / a)
  have hJm' : 480 < Jm * a := by rwa [div_lt_iff₀ ha] at hJm
  let Mj : ℕ → ℝ := fun j => Mz (z j)
  have hMj : ∀ j, 0 < Mj j := fun j => hMzpos _ (hzpos j)
  have hMsum : ∀ j < Jm, Mj j ≤ ∑ i ∈ Finset.range Jm, Mj i := fun j hj =>
    Finset.single_le_sum (fun i _ => (hMj i).le) (Finset.mem_range.2 hj)
  refine ⟨∑ i ∈ Finset.range Jm, Mj i, lt_of_lt_of_le (hMj 0) (hMsum 0 ?_), ?_⟩
  · rcases Nat.eq_zero_or_pos Jm with h | h
    · rw [h] at hJm'; norm_num at hJm'
    · exact h
  -- finitely many graph events
  have hev1 := whp_forall_lt (p := half) (Q := fun j n G => ∀ S : Finset (Fin n),
      (S.card : ℝ) ≤ Mj j * lg n → ∃ Q : ℕ, (Q : ℝ) ≤ (2 + a) * lg n ∧
        CliquePartition G S Q (Bf (Mj j))) Jm fun j _ => (hBf (Mj j) (hMj j)).2
  have hev2 := whp_forall_lt (p := half) (Q := fun j n G => RectEvent (Mj j + 3 * tf (Mj j))
      (tf (Mj j) * (1 + Bf (Mj j))) 0 n G) Jm fun j _ =>
    rect_whp (by have := hMj j; positivity) _ (le_refl 0) (by norm_num)
  have hα := indep_whp (ε := 1) one_pos
  refine (((hev1.and hev2).and (hα.and match_whp))).mono ?_
  have hLt : ∀ᶠ n : ℕ in atTop, ∀ j < Jm, 2 * (tf (Mj j) : ℝ) ≤ a * lg n := by
    refine (Filter.eventually_all_finite (Set.finite_lt_nat Jm)).2 fun j _ => ?_
    filter_upwards [tendsto_lg.eventually_ge_atTop (2 * (tf (Mj j) : ℝ) / a)] with n hn
    rwa [div_le_iff₀ ha, mul_comm (lg n)] at hn
  filter_upwards [hLt, tendsto_lg.eventually_ge_atTop (3 / a ^ 2),
    tendsto_lg.eventually_ge_atTop (7 / a), eventually_ge_atTop 2]
    with n hLt hLa hL7 hn G ⟨⟨hG1, hG2⟩, hGα, hGm⟩ E hE
  have hL := one_le_lg hn
  have hL0 : 0 < lg n := by linarith
  rw [div_le_iff₀ (by positivity)] at hLa hL7
  have hα3 : ∀ A : Finset (Fin n), IsIndepSet G A → (A.card : ℝ) ≤ 3 * lg n := fun A hA =>
    (hGα A hA).trans (by linarith)
  obtain ⟨R0, C0, hR0, hC0, hcov0⟩ := exists_cover hGm hL0 hE
  have hEcard := pair_card_le hE hcov0 hL0.le hR0 hC0 hα3
  let d1 : Fin n → ℝ := fun v => ((E.filter fun x => x.1 = v).card : ℝ)
  let d2 : Fin n → ℝ := fun v => ((E.filter fun x => x.2 = v).card : ℝ)
  obtain ⟨j, hj, hband⟩ := exists_band E (fun x => d1 x.1) (fun x => d2 x.2) z hzanti
    (J := Jm) (a := a) hL0 hEcard (by nlinarith [sq_nonneg (lg n), mul_pos hL0 hL0])
  set M := Mj j with hMdef
  set bad := E.filter fun x => (z (j + 1) * lg n < d1 x.1 ∧ d1 x.1 ≤ z j * lg n) ∨
      (z (j + 1) * lg n < d2 x.2 ∧ d2 x.2 ≤ z j * lg n) with hbad
  set E1 := E \ bad with hE1
  have hE1E : E1 ⊆ E := Finset.sdiff_subset
  have hzj := hzpos j
  let R := R0 ∪ Finset.univ.filter fun v => z j * lg n < d1 v
  let C := C0 ∪ Finset.univ.filter fun v => z j * lg n < d2 v
  have hcardcov : ∀ (S0 : Finset (Fin n)) (φ : Fin n × Fin n → Fin n), (S0.card : ℝ) ≤ 40 * lg n →
      ((S0 ∪ Finset.univ.filter fun v => z j * lg n <
        ((E.filter fun x => φ x = v).card : ℝ)).card : ℝ) ≤ M * lg n := by
    intro S0 φ hS0
    have h1 := card_heavy_le E φ (mul_pos hzj hL0) hEcard
    have h2 : 240 * lg n ^ 2 / (z j * lg n) = 240 / z j * lg n := by field_simp
    rw [h2] at h1
    have h3 := Finset.card_union_le S0 (Finset.univ.filter fun v => z j * lg n <
      ((E.filter fun x => φ x = v).card : ℝ))
    have h4 : ((S0 ∪ Finset.univ.filter fun v => z j * lg n <
        ((E.filter fun x => φ x = v).card : ℝ)).card : ℝ) ≤ S0.card +
        (Finset.univ.filter fun v => z j * lg n < ((E.filter fun x => φ x = v).card : ℝ)).card := by
      exact_mod_cast h3
    have h5 : M * lg n = 40 * lg n + 240 / z j * lg n := by
      simp only [hMdef, Mj, Mz]; ring
    linarith
  have hRc : (R.card : ℝ) ≤ M * lg n := hcardcov R0 Prod.fst hR0
  have hCc : (C.card : ℝ) ≤ M * lg n := hcardcov C0 Prod.snd hC0
  obtain ⟨QR, hQR, hRp⟩ := hG1 j hj R hRc
  obtain ⟨QC, hQC, hCp⟩ := hG1 j hj C hCc
  set Q := ⌈(2 + 2 * a) * lg n⌉₊ with hQ
  have hQ1 : (2 + 2 * a) * lg n ≤ Q := Nat.le_ceil _
  have hQ2 : (Q : ℝ) < (2 + 2 * a) * lg n + 1 := Nat.ceil_lt_add_one (by positivity)
  have hQR' : QR ≤ Q := by
    have : (QR : ℝ) ≤ Q := hQR.trans (le_trans (by nlinarith) hQ1)
    exact_mod_cast this
  have hQC' : QC ≤ Q := by
    have : (QC : ℝ) ≤ Q := hQC.trans (le_trans (by nlinarith) hQ1)
    exact_mod_cast this
  obtain ⟨hδ0, ht1, ht2⟩ := hδf M (hMj j)
  have hzδ : z (j + 1) ≤ δf M := by rw [hzs]; exact min_le_right _ _
  have hout : ∀ x ∈ E1, x ∉ bad := fun x hx => (Finset.mem_sdiff.1 hx).2
  obtain ⟨I, J, h1, h2, h3⟩ := square_core (hE.mono hE1E) (R := R) (C := C)
    (fun x hx => (hcov0 x (hE1E hx)).imp (fun h => Finset.mem_union_left _ h)
      fun h => Finset.mem_union_left _ h)
    ha (hMj j) hδ0 ht1 ht2 (hG2 j hj) hL (by linarith) (hLt j hj) hα3 hRc hCc
    (hRp.mono hQR' le_rfl) (hCp.mono hQC' le_rfl) hQ1
    (fun x hx hxC => by
      have h4 : d2 x.2 ≤ z j * lg n := by
        by_contra! h
        exact hxC (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
      have h5 : d2 x.2 ≤ z (j + 1) * lg n := by
        by_contra! h
        exact hout x hx (Finset.mem_filter.2 ⟨hE1E hx, Or.inr ⟨h, h4⟩⟩)
      refine le_trans ?_ (h5.trans (mul_le_mul_of_nonneg_right hzδ hL0.le))
      exact Nat.cast_le.2 (Finset.card_le_card (Finset.filter_subset_filter _ hE1E)))
    (fun x hx hxR => by
      have h4 : d1 x.1 ≤ z j * lg n := by
        by_contra! h
        exact hxR (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
      have h5 : d1 x.1 ≤ z (j + 1) * lg n := by
        by_contra! h
        exact hout x hx (Finset.mem_filter.2 ⟨hE1E hx, Or.inl ⟨h, h4⟩⟩)
      refine le_trans ?_ (h5.trans (mul_le_mul_of_nonneg_right hzδ hL0.le))
      exact Nat.cast_le.2 (Finset.card_le_card (Finset.filter_subset_filter _ hE1E)))
  have hsplit : ∀ (P : Fin n × Fin n → Prop) [DecidablePred P],
      ((E.filter P).card : ℝ) ≤ (E1.filter P).card + a * lg n ^ 2 := by
    intro P _
    have h4 : E.filter P ⊆ E1.filter P ∪ bad := by
      intro x hx
      obtain ⟨hx, hP⟩ := Finset.mem_filter.1 hx
      by_cases h : x ∈ bad
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hx, h⟩, hP⟩)
    have h5 : ((E.filter P).card : ℝ) ≤ (E1.filter P).card + bad.card := by
      exact_mod_cast (Finset.card_le_card h4).trans (Finset.card_union_le _ _)
    linarith
  have hE1c : (E.card : ℝ) ≤ E1.card + a * lg n ^ 2 := by
    have := hsplit fun _ => True
    simpa using this
  obtain ⟨hnA, hnB⟩ := master_numerics ha ha4 hL hL7 (Nat.cast_nonneg Q) hQ2.le
  refine ⟨R, C, I, J, hRc.trans (mul_le_mul_of_nonneg_right (hMsum j hj) hL0.le),
    hCc.trans (mul_le_mul_of_nonneg_right (hMsum j hj) hL0.le), ?_, ?_, ?_⟩
  · linarith
  · have := hsplit fun x => x.2 ∉ C
    linarith
  · have := hsplit fun x => x.1 ∉ R
    linarith

/-- Two-letter words as pairs. -/
def toPair {V : Type*} (x : Fin 2 → V) : V × V := (x 0, x 1)

lemma toPair_injective {V : Type*} : Function.Injective (toPair : (Fin 2 → V) → V × V) := by
  intro x y h
  funext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

lemma pairIndep_image {V : Type*} [DecidableEq V] {G : SimpleGraph V} {C : Finset (Fin 2 → V)}
    (hC : IsIndepSet (strongPower G 2) C) : PairIndep G (C.image toPair) := by
  intro x hx y hy hxy h1 h2
  obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨t, ht⟩ := isIndepSet_iff.1 hC x' hx' y' hy' fun h => hxy (by rw [h])
  fin_cases t
  · exact ht h1
  · exact ht h2

/-- Upper half of **Theorem 3(a)**. -/
theorem square_upper_whp {ε : ℝ} (hε : 0 < ε) : Whp half (fun n G =>
    (indepNumber (strongPower G 2) : ℝ) ≤ (4 + ε) * lg n ^ 2) := by
  set a := min (ε / 22) (1 / 8) with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ ε / 22 := min_le_left _ _
  obtain ⟨M, -, h⟩ := square_master ha0 (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
  refine h.mono (Eventually.of_forall fun n G hG => ?_)
  classical
  obtain ⟨C, hC, hCc⟩ := exists_indepSet_card_eq_indepNumber (strongPower G 2)
  obtain ⟨R, C', I, J, -, -, h1, -, -⟩ := hG _ (pairIndep_image hC)
  rw [Finset.card_image_of_injective _ toPair_injective, hCc] at h1
  have h2 : (0 : ℝ) ≤ I * J := by positivity
  have h3 : (4 + 22 * a) * lg n ^ 2 ≤ (4 + ε) * lg n ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  linarith

lemma sq_indepNumber_le {n : ℕ} (G : SimpleGraph (Fin n)) :
    (indepNumber G : ℝ) ^ 2 ≤ indepNumber (strongPower G 2) := by
  have h1 := indepNumber_strongPower_add_ge G 1 1
  have h2 := indepNumber_le_indepNumber_strongPower_one G
  have h3 : indepNumber G * indepNumber G ≤ indepNumber (strongPower G 2) :=
    (Nat.mul_le_mul h2 h2).trans h1
  rw [sq]; exact_mod_cast h3

/-- **Theorem 3(a).** `α(G^{⊠2}) = (4+o(1)) (log₂ n)²` with high probability. -/
theorem square_asymptotic {ε : ℝ} (hε : 0 < ε) : Whp half (fun n G =>
    |(indepNumber (strongPower G 2) : ℝ) / lg n ^ 2 - 4| ≤ ε) := by
  set e := min (ε / 4) 1 with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ ε / 4 := min_le_left _ _
  have he2 : e ≤ 1 := min_le_right _ _
  refine ((square_upper_whp hε).and (indep_lower_whp he0 (by linarith))).mono ?_
  filter_upwards [eventually_ge_atTop 2] with n hn G ⟨h1, h2⟩
  have hL := one_le_lg hn
  have hLL : 0 < lg n ^ 2 := by positivity
  have h3 : ((2 - e) * lg n) ^ 2 ≤ (indepNumber G : ℝ) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) h2 2
  have h4 := h3.trans (sq_indepNumber_le G)
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hLL]
    have : (-ε + 4) * lg n ^ 2 ≤ (2 - e) ^ 2 * lg n ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) hLL.le
    nlinarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hLL]; linarith

/-- **Theorem 3(a), second form.** `α(G^{⊠2}) = (1+o(1)) α(G)²` with high probability. -/
theorem square_ratio {ε : ℝ} (hε : 0 < ε) : Whp half (fun n G =>
    (indepNumber G : ℝ) ^ 2 ≤ indepNumber (strongPower G 2) ∧
      (indepNumber (strongPower G 2) : ℝ) ≤ (1 + ε) * (indepNumber G : ℝ) ^ 2) := by
  set e := min (ε / 4) (1 / 2) with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ ε / 4 := min_le_left _ _
  have he2 : e ≤ 1 / 2 := min_le_right _ _
  refine ((square_upper_whp he0).and (indep_lower_whp he0 (by linarith))).mono ?_
  filter_upwards [eventually_ge_atTop 2] with n hn G ⟨h1, h2⟩
  refine ⟨sq_indepNumber_le G, h1.trans ?_⟩
  have hL := one_le_lg hn
  have hLL : 0 < lg n ^ 2 := by positivity
  have h3 : ((2 - e) * lg n) ^ 2 ≤ (indepNumber G : ℝ) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) h2 2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 1 + ε))
  have h4 : 4 + e ≤ (1 + ε) * (2 - e) ^ 2 := by nlinarith [sq_nonneg e, mul_pos hε he0]
  calc _ ≤ (1 + ε) * (2 - e) ^ 2 * lg n ^ 2 := mul_le_mul_of_nonneg_right h4 hLL.le
    _ = _ := by ring

/-- **Theorem 3(b).** Near-extremal codes concentrate on `O(log n)` rows or columns. -/
theorem square_stability {ρ : ℝ} (hρ : 0 < ρ) : ∃ γ : ℝ, 0 < γ ∧ ∃ M : ℝ, 0 < M ∧
    Whp half (fun n G => ∀ C : Finset (Fin 2 → Fin n), IsIndepSet (strongPower G 2) C →
      (4 - γ) * lg n ^ 2 ≤ C.card →
      ∃ (i : Fin 2) (S : Finset (Fin n)), (S.card : ℝ) ≤ M * lg n ∧
        ((C.filter fun x => x i ∉ S).card : ℝ) ≤ ρ * lg n ^ 2) := by
  set s := min (ρ / 32) (1 / 32) with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ ρ / 32 := min_le_left _ _
  have hs2 : s ≤ 1 / 32 := min_le_right _ _
  -- `a = s²`, so that `√(23 a) ≤ 5 s`
  have ha0 : 0 < s ^ 2 := by positivity
  have ha1 : s ^ 2 < 1 / 4 := by nlinarith
  obtain ⟨M, hM, h⟩ := square_master ha0 ha1
  refine ⟨s ^ 2, ha0, M, hM, h.mono ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn G hG C hC hbig
  classical
  have hL := one_le_lg hn
  have hL0 : 0 < lg n := by linarith
  obtain ⟨R, C', I, J, hR, hC', h1, h2, h3⟩ := hG _ (pairIndep_image hC)
  rw [Finset.card_image_of_injective _ toPair_injective] at h1
  rw [Finset.filter_image, Finset.card_image_of_injective _ toPair_injective] at h2 h3
  have hIJ : (I : ℝ) * J ≤ 23 * s ^ 2 * lg n ^ 2 := by linarith
  have hmin : (I : ℝ) ≤ 5 * s * lg n ∨ (J : ℝ) ≤ 5 * s * lg n := by
    by_contra! hcon
    have := mul_lt_mul'' hcon.1 hcon.2 (by positivity) (by positivity)
    nlinarith [sq_nonneg (s * lg n), mul_pos hs0 hL0]
  have hfin : ∀ X K : ℝ, X ≤ 3 * lg n * K + 8 * s ^ 2 * lg n ^ 2 → K ≤ 5 * s * lg n →
      X ≤ ρ * lg n ^ 2 := by
    intro X K hX hK
    have h4 : 3 * lg n * K ≤ 3 * lg n * (5 * s * lg n) :=
      mul_le_mul_of_nonneg_left hK (by positivity)
    have h5 : (15 * s + 8 * s ^ 2) * lg n ^ 2 ≤ ρ * lg n ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    nlinarith
  rcases hmin with h4 | h4
  · exact ⟨1, C', hC', hfin _ _ h2 h4⟩
  · exact ⟨0, R, hR, hfin _ _ h3 h4⟩

/-- **Corollary 2.** Bounds for all lengths when all but two coordinates have restricted
alphabets. -/
theorem codim_two {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) : Whp half (fun n G =>
    ∀ k : ℕ, 1 ≤ k → ∀ C : Finset (Fin k → Fin n), IsIndepSet (strongPower G k) C →
      ∀ T : Finset (Fin k), k ≤ T.card + 2 →
        (∀ i ∈ T, ((C.image fun x => x i).card : ℝ) ≤ M * lg n) →
        (C.card : ℝ) ≤ ((2 + ε) * lg n) ^ k) := by
  set e := min ε (1 / 2) with he
  have he0 : 0 < e := by positivity
  obtain ⟨B, -, hB⟩ := clique_partition_whp hM he0 (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
  refine ((hB.and (indep_whp hε)).and (square_upper_whp hε)).mono ?_
  filter_upwards [eventually_ge_atTop 2] with n hn G ⟨⟨h1, h2⟩, h3⟩ k hk C hC T hT hTM
  classical
  have hL := one_le_lg hn
  have hL0 : 0 < lg n := by linarith
  set Λ := (2 + ε) * lg n with hΛ
  have hΛ0 : 0 < Λ := by positivity
  have hsq : (indepNumber (strongPower G 2) : ℝ) ≤ Λ ^ 2 := by
    refine h3.trans ?_
    rw [hΛ, mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  rcases Nat.lt_or_ge k 2 with hk1 | hk2
  · obtain rfl : k = 1 := by omega
    have hinj : Function.Injective fun x : Fin 1 → Fin n => x 0 := fun x y h =>
      funext fun i => by rw [Subsingleton.elim i 0]; exact h
    have h4 := h2 (C.image fun x => x 0) (by
      intro u hu v hv huv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨t, ht⟩ := isIndepSet_iff.1 hC x hx y hy fun h => huv.ne (by rw [h])
      rw [Subsingleton.elim t 0] at ht
      exact ht (Or.inr huv))
    rw [Finset.card_image_of_injective _ hinj] at h4
    rwa [pow_one]
  · obtain ⟨T', hT', hT'c⟩ := Finset.exists_subset_card_eq (show k - 2 ≤ T.card by omega)
    have hlab : ∀ i : Fin k, ∃ (Q : ℕ) (f : Fin n → ℕ), i ∈ T' → (Q : ℝ) ≤ Λ ∧
        (∀ v ∈ C.image (fun x => x i), f v < Q) ∧
        ∀ l, G.IsClique (((C.image fun x => x i).filter fun v => f v = l : Finset (Fin n)) :
          Set (Fin n)) := by
      intro i
      by_cases hi : i ∈ T'
      · obtain ⟨Q, hQ, f, hf1, hf2⟩ := h1 _ (hTM i (hT' hi))
        refine ⟨Q, f, fun _ => ⟨hQ.trans ?_, hf1, fun l => (hf2 l).1⟩⟩
        have : e ≤ ε := min_le_left _ _
        rw [hΛ]; gcongr
      · exact ⟨0, fun _ => 0, fun h => absurd h hi⟩
    choose Q f hQf using hlab
    let φ : (Fin k → Fin n) → (Fin k → ℕ) := fun x i => if i ∈ T' then f i (x i) else 0
    have hcell : ∀ b ∈ C.image φ, (C.filter fun x => φ x = b).card ≤
        indepNumber (strongPower G 2) := by
      intro b _
      have h4 := card_le_of_compat (C := C.filter fun x => φ x = b)
        (fun x hx y hy => hC x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1) T'
        (fun x hx y hy t ht => by
          obtain ⟨hx, hxb⟩ := Finset.mem_filter.1 hx
          obtain ⟨hy, hyb⟩ := Finset.mem_filter.1 hy
          by_cases h : x t = y t
          · exact Or.inl h
          · have e1 : f t (x t) = b t := by
              have := congrFun hxb t
              simpa only [φ, ite_eq_left ht] using this
            have e2 : f t (y t) = b t := by
              have := congrFun hyb t
              simpa only [φ, ite_eq_left ht] using this
            exact Or.inr ((hQf t ht).2.2 (b t)
              (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hx, e1⟩))
              (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hy, e2⟩)) h))
      rwa [hT'c, show k - (k - 2) = 2 by omega] at h4
    have h5 : C.card ≤ indepNumber (strongPower G 2) * (C.image φ).card :=
      Finset.card_le_mul_card_image C _ hcell
    have h6 : (C.image φ).card ≤ ∏ i ∈ T', Q i := by
      have h7 : C.image φ ⊆ Fintype.piFinset fun i =>
          if i ∈ T' then Finset.range (Q i) else {0} := by
        intro b hb
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hb
        refine Fintype.mem_piFinset.2 fun i => ?_
        by_cases hi : i ∈ T'
        · simp only [φ, ite_eq_left hi]
          exact Finset.mem_range.2 ((hQf i hi).2.1 _ (Finset.mem_image_of_mem _ hx))
        · simp only [φ, ite_eq_right hi]; exact Finset.mem_singleton_self _
      refine (Finset.card_le_card h7).trans (le_of_eq ?_)
      rw [Fintype.card_piFinset, ← Finset.prod_subset (Finset.subset_univ T')]
      · exact Finset.prod_congr rfl fun i hi => by rw [ite_eq_left hi, Finset.card_range]
      · intro i _ hi; rw [ite_eq_right hi, Finset.card_singleton]
    have h8 : ((∏ i ∈ T', Q i : ℕ) : ℝ) ≤ Λ ^ (k - 2) := by
      push_cast
      calc _ ≤ ∏ _i ∈ T', Λ := Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _)
            fun i hi => (hQf i hi).1
        _ = _ := by rw [Finset.prod_const, hT'c]
    calc (C.card : ℝ) ≤ indepNumber (strongPower G 2) * (C.image φ).card := by exact_mod_cast h5
      _ ≤ Λ ^ 2 * Λ ^ (k - 2) := by
          have : ((C.image φ).card : ℝ) ≤ Λ ^ (k - 2) := le_trans (by exact_mod_cast h6) h8
          gcongr
      _ = Λ ^ k := by rw [← pow_add]; congr 1; omega

end InfoTheory.PaperProofs.ShannonCapacityRandomGraphs
