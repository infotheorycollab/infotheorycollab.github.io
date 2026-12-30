import InfoTheory.PaperProofs.BooleanSliceSharpMlsiSupport.Dense
import InfoTheory.PaperProofs.BooleanSliceSharpMlsiSupport.Singleton

/-! The modified log-Sobolev constant itself: its definition through the Dirichlet form, the
identity `n ρ₀(n,k) = inf I_n / D`, the one-coordinate upper bound, and Theorem 1(a). -/

namespace InfoTheory.PaperProofs.BooleanSliceSharpMlsi

open Finset Real

/-! ### Definitions from the introduction -/

/-- The mean of a function under the uniform law `μ` on the slice. -/
noncomputable def sliceMean {n k : ℕ} (f : Slice n k → ℝ) : ℝ :=
  (∑ S, f S) / Fintype.card (Slice n k)

/-- The Bernoulli--Laplace Dirichlet form with swap rate `1/n²`. For `i ∈ S` and `j ∉ S`, the
state `sliceSwap i j S` is `(S \ {i}) ∪ {j}` (`sliceSwap_val`). -/
noncomputable def dirichletForm {n k : ℕ} (f g : Slice n k → ℝ) : ℝ :=
  1 / (2 * (n : ℝ) ^ 2) * sliceMean fun S =>
    ∑ i ∈ S.val, ∑ j ∈ S.valᶜ, (f (sliceSwap i j S) - f S) * (g (sliceSwap i j S) - g S)

/-- The entropy functional `Ent_μ(f) = E[f log f] - E[f] log E[f]`. -/
noncomputable def sliceEnt {n k : ℕ} (f : Slice n k → ℝ) : ℝ :=
  sliceMean (fun S => f S * log (f S)) - sliceMean f * log (sliceMean f)

/-- The modified log-Sobolev constant `ρ₀(n,k)`. -/
noncomputable def mlsiConstant (n k : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ f : Slice n k → ℝ, (∀ S, 0 < f S) ∧ (¬ ∃ c, ∀ S, f S = c) ∧
    r = dirichletForm f (fun S => log (f S)) / sliceEnt f}

theorem sliceSwap_val {n k : ℕ} (S : Slice n k) {i j : Fin n} (hi : i ∈ S.val) (hj : j ∉ S.val) :
    (sliceSwap i j S).val = insert j (S.val.erase i) := by
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  ext x
  change x ∈ S.val.map (Equiv.swap i j).toEmbedding ↔ _
  rw [Finset.mem_map_equiv, Equiv.symm_swap]
  rcases eq_or_ne x i with rfl | hx
  · rw [Equiv.swap_apply_left]; simp [hj, hij]
  rcases eq_or_ne x j with rfl | hx'
  · rw [Equiv.swap_apply_right]; simp [hi]
  · rw [Equiv.swap_apply_of_ne_of_ne hx hx']; simp [hx, hx']

section general
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}

theorem uniformSlice_pmf [Nonempty (SliceOn ι k)] (S : SliceOn ι k) :
    (uniformSlice : ProbDist (SliceOn ι k)).pmf S = 1 / (Fintype.card (SliceOn ι k) : ℝ) := rfl

theorem uniformSlice_pos [Nonempty (SliceOn ι k)] (S : SliceOn ι k) :
    0 < (uniformSlice : ProbDist (SliceOn ι k)).pmf S := by
  rw [uniformSlice_pmf]
  exact div_pos one_pos (by exact_mod_cast Fintype.card_pos)

theorem klNats_uniform_pos [Nonempty (SliceOn ι k)] (P : ProbDist (SliceOn ι k))
    (hne : P ≠ uniformSlice) : 0 < klNats P uniformSlice := by
  have hac : AbsCont P (uniformSlice : ProbDist (SliceOn ι k)) :=
    fun s h => ((uniformSlice_pos s).ne' h).elim
  rw [klNats_eq]
  exact mul_pos (log_pos (by norm_num)) (lt_of_le_of_ne
    (InfoTheory.Bridge.klDivergence_nonneg _ _ hac)
    (Ne.symm fun h => hne ((InfoTheory.Bridge.klDivergence_eq_zero_iff _ _ hac).mp h)))

/-- The energy `I_n` as the sum over ordered occupied/unoccupied pairs of
`(P(S) - P(S^{ij})) log (P(S)/P(S^{ij}))`. -/
theorem swapEnergy_eq_exchange (P : ProbDist (SliceOn ι k)) (hP : ∀ s, 0 < P.pmf s) :
    2 * (Fintype.card ι : ℝ) * swapEnergy P = ∑ S, ∑ i ∈ S.val, ∑ j ∈ S.valᶜ,
      (P.pmf (sliceSwap i j S) - P.pmf S) *
        (log (P.pmf (sliceSwap i j S)) - log (P.pmf S)) := by
  let D : ι → ι → SliceOn ι k → ℝ := fun i j S => (P.pmf (sliceSwap i j S) - P.pmf S) *
        (log (P.pmf (sliceSwap i j S)) - log (P.pmf S))
  have hinv (i j : ι) (S : SliceOn ι k) : sliceSwap i j (sliceSwap i j S) = S :=
    (sliceSwap i j).symm_apply_apply S
  have hD (i j : ι) (S : SliceOn ι k) : D i j (sliceSwap i j S) = D i j S := by
    simp only [D, hinv]; ring
  have hDsymm (i j : ι) (S : SliceOn ι k) : D i j S = D j i S := by
    simp only [D, sliceSwap_comm i j]
  have hDzero (i j : ι) (S : SliceOn ι k) (h : i ∈ S.val ↔ j ∈ S.val) : D i j S = 0 := by
    simp only [D, sliceSwap_eq_self i j S h]; ring
  have h1 (i j : ι) : ∑ S, P.pmf S * swapLog P i j S = (∑ S, D i j S) / 2 := by
    have e1 : ∑ S, P.pmf S * swapLog P i j S =
        ∑ S, P.pmf (sliceSwap i j S) * swapLog P i j (sliceSwap i j S) :=
      (Fintype.sum_equiv (sliceSwap i j) _ _ fun S => rfl).symm
    have e2 : ∑ S, P.pmf S * swapLog P i j S + ∑ S, P.pmf (sliceSwap i j S) *
        swapLog P i j (sliceSwap i j S) = ∑ S, D i j S := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp only [D, swapLog, hinv]
      rw [log_div (hP _).ne' (hP _).ne', log_div (hP _).ne' (hP _).ne']
      ring
    rw [← e1] at e2
    linarith
  have h2 : 2 * (Fintype.card ι : ℝ) * swapEnergy P = ∑ i, ∑ j, (∑ S, D i j S) / 2 := by
    rw [swapEnergy_eq_swapLog]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => h1 i j
  have h3 (i j : ι) : (∑ S, D i j S) =
      (∑ S : SliceOn ι k, if i ∈ S.val ∧ j ∉ S.val then D i j S else 0) +
        ∑ S : SliceOn ι k, if j ∈ S.val ∧ i ∉ S.val then D j i S else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hi : i ∈ S.val <;> by_cases hj : j ∈ S.val
    · simp [hi, hj, hDzero i j S]
    · simp [hi, hj]
    · simp [hi, hj, hDsymm i j]
    · simp [hi, hj, hDzero i j S]
  simp_rw [h2, h3, add_div, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j =>
    (∑ S : SliceOn ι k, if j ∈ S.val ∧ i ∉ S.val then D j i S else 0) / 2)]
  rw [← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib, add_halves]
  simp_rw [Finset.sum_comm (t := (univ : Finset (SliceOn ι k)))]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_subset (Finset.subset_univ S.val)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_subset (Finset.subset_univ S.valᶜ)]
    · exact Finset.sum_congr rfl fun j hj => by
        rw [ite_eq_left (show i ∈ S.val ∧ j ∉ S.val from ⟨hi, Finset.mem_compl.mp hj⟩)]
    · intro j _ hj
      have : j ∈ S.val := by simpa using hj
      simp [this]
  · intro i _ hi
    simp [hi]

/-! ### Complementation -/

/-- Complementation of slices. -/
def complEquiv (h : k ≤ Fintype.card ι) : SliceOn ι (Fintype.card ι - k) ≃ SliceOn ι k where
  toFun S := ⟨S.valᶜ, by rw [Finset.card_compl, S.property]; omega⟩
  invFun S := ⟨S.valᶜ, by rw [Finset.card_compl, S.property]⟩
  left_inv S := Subtype.ext (compl_compl S.val)
  right_inv S := Subtype.ext (compl_compl S.val)

theorem complEquiv_swap (h : k ≤ Fintype.card ι) (i j : ι)
    (S : SliceOn ι (Fintype.card ι - k)) :
    complEquiv h (sliceSwap i j S) = sliceSwap i j (complEquiv h S) := by
  apply Subtype.ext
  ext x
  change x ∈ (S.val.map (Equiv.swap i j).toEmbedding)ᶜ ↔
    x ∈ (S.valᶜ).map (Equiv.swap i j).toEmbedding
  rw [Finset.mem_compl, Finset.mem_map_equiv, Finset.mem_map_equiv, Finset.mem_compl]

/-- Complementation preserves the divergence from uniform and the swap energy. -/
theorem exists_complement_law [Nonempty (SliceOn ι k)] (h : k ≤ Fintype.card ι)
    (P : ProbDist (SliceOn ι k)) (hP : ∀ s, 0 < P.pmf s) :
    ∃ (_ : Nonempty (SliceOn ι (Fintype.card ι - k)))
      (Q : ProbDist (SliceOn ι (Fintype.card ι - k))),
      (∀ s, 0 < Q.pmf s) ∧ klNats Q uniformSlice = klNats P uniformSlice ∧
        swapEnergy Q = swapEnergy P := by
  haveI : Nonempty (SliceOn ι (Fintype.card ι - k)) := ⟨(complEquiv h).symm (Classical.arbitrary _)⟩
  refine ⟨this, ⟨fun S => P.pmf (complEquiv h S), fun S => P.nonneg _, ?_⟩, fun S => hP _, ?_, ?_⟩
  · rw [← P.sum_one]
    exact Fintype.sum_equiv (complEquiv h) _ _ fun _ => rfl
  · refine Fintype.sum_equiv (complEquiv h) _ _ fun S => ?_
    rw [uniformSlice_pmf, uniformSlice_pmf, Fintype.card_congr (complEquiv h)]
  · unfold swapEnergy
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    refine Fintype.sum_equiv (complEquiv h) _ _ fun S => ?_
    change P.pmf (complEquiv h S) * log (P.pmf (complEquiv h S) /
      P.pmf (complEquiv h (sliceSwap i j S))) = _
    rw [complEquiv_swap]
    rfl

/-! ### One-coordinate laws -/

theorem siteMass_uniform [Nonempty (SliceOn ι k)] (i : ι) :
    siteMass (uniformSlice : ProbDist (SliceOn ι k)) i = (k : ℝ) / Fintype.card ι := by
  have h (j : ι) : siteMass (uniformSlice : ProbDist (SliceOn ι k)) i =
      siteMass (uniformSlice : ProbDist (SliceOn ι k)) j := by
    refine Fintype.sum_equiv (sliceSwap i j) _ _ fun S => ?_
    simp only [swap_mem_right]
    rfl
  have h2 := sum_siteMass (uniformSlice : ProbDist (SliceOn ι k))
  simp_rw [← h] at h2
  haveI : Nonempty ι := ⟨i⟩
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at h2
  rw [eq_div_iff (by exact_mod_cast Fintype.card_ne_zero), mul_comm]
  exact h2

/-- The one-coordinate tilt with `P(i ∈ S) = x`: its divergence is `d(x,p)` and its energy is
`(x-p)(ℓ(x)-ℓ(p))`. -/
theorem exists_dictator_law [Nonempty (SliceOn ι k)] (hk : 0 < k) (hkn : k < Fintype.card ι)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ P : ProbDist (SliceOn ι k), (∀ s, 0 < P.pmf s) ∧
      klNats P uniformSlice = binaryKL x ((k : ℝ) / Fintype.card ι) ∧
      swapEnergy P = (x - (k : ℝ) / Fintype.card ι) *
        (logOdds x - logOdds ((k : ℝ) / Fintype.card ι)) := by
  have hn0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hk.trans hkn
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (hk.trans hkn)
  let i₀ : ι := Classical.arbitrary ι
  set p : ℝ := (k : ℝ) / Fintype.card ι with hpdef
  have hp : p ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by exact_mod_cast hk) hn0, (div_lt_one hn0).mpr (by exact_mod_cast hkn)⟩
  have hp1 : 0 < 1 - p := sub_pos.mpr hp.2
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hp0 := hp.1
  have hx0 := hx.1
  let U : ProbDist (SliceOn ι k) := uniformSlice
  have hin : ∑ S : SliceOn ι k, (if i₀ ∈ S.val then U.pmf S else 0) = p := siteMass_uniform i₀
  have hout : ∑ S : SliceOn ι k, (if i₀ ∈ S.val then 0 else U.pmf S) = 1 - p := by
    rw [← hin, ← U.sum_one, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
  have hsplit (a b : ℝ) : ∑ S : SliceOn ι k, U.pmf S * (if i₀ ∈ S.val then a else b) =
      p * a + (1 - p) * b := by
    rw [← hout, ← hin, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
  let w : SliceOn ι k → ℝ := fun S => if i₀ ∈ S.val then x / p else (1 - x) / (1 - p)
  have hw (S : SliceOn ι k) : 0 < w S := by
    dsimp only [w]; split_ifs <;> positivity
  let P : ProbDist (SliceOn ι k) :=
    { pmf := fun S => U.pmf S * w S
      nonneg := fun S => mul_nonneg (U.nonneg S) (hw S).le
      sum_one := by rw [hsplit]; field_simp; ring }
  have hP (S : SliceOn ι k) : 0 < P.pmf S := mul_pos (uniformSlice_pos S) (hw S)
  refine ⟨P, hP, ?_, ?_⟩
  · have e (S : SliceOn ι k) : P.pmf S * log (P.pmf S / U.pmf S) =
        U.pmf S * (if i₀ ∈ S.val then x / p * log (x / p) else
          (1 - x) / (1 - p) * log ((1 - x) / (1 - p))) := by
      change U.pmf S * w S * log (U.pmf S * w S / U.pmf S) = _
      rw [mul_div_cancel_left₀ _ (uniformSlice_pos S).ne']
      dsimp only [w]; split_ifs <;> ring
    change ∑ S, P.pmf S * log (P.pmf S / U.pmf S) = _
    simp_rw [e]
    rw [hsplit, binaryKL]
    field_simp
  · set R := logOdds x - logOdds p with hR
    have hlog1 : log (x / p / ((1 - x) / (1 - p))) = R := by
      rw [hR, logOdds_eq hx, logOdds_eq hp, log_div (by positivity) (by positivity),
        log_div hx0.ne' hp0.ne', log_div hx1.ne' hp1.ne']; ring
    have hlog2 : log ((1 - x) / (1 - p) / (x / p)) = -R := by
      rw [← hlog1, ← log_inv, inv_div]
    have hratio (i j : ι) (S : SliceOn ι k) :
        swapLog P i j S = log (w S / w (sliceSwap i j S)) := by
      change log (U.pmf S * w S / (U.pmf (sliceSwap i j S) * w (sliceSwap i j S))) = _
      rw [show U.pmf (sliceSwap i j S) = U.pmf S from rfl,
        mul_div_mul_left _ _ (uniformSlice_pos S).ne']
    have hmem (i j : ι) (S : SliceOn ι k) : i₀ ∈ (sliceSwap i j S).val ↔
        Equiv.swap i j i₀ ∈ S.val := by
      change i₀ ∈ S.val.map (Equiv.swap i j).toEmbedding ↔ _
      rw [Finset.mem_map_equiv, Equiv.symm_swap]
    have hrow (S : SliceOn ι k) : ∑ i, ∑ j, swapLog P i j S =
        2 * ∑ j, (if i₀ ∈ S.val ∧ j ∉ S.val then R else if j ∈ S.val ∧ i₀ ∉ S.val then -R else 0) := by
      have h0 (j : ι) : swapLog P i₀ j S =
          (if i₀ ∈ S.val ∧ j ∉ S.val then R else if j ∈ S.val ∧ i₀ ∉ S.val then -R else 0) := by
        rw [hratio]
        dsimp only [w]
        simp only [hmem, Equiv.swap_apply_left]
        by_cases h1 : i₀ ∈ S.val <;> by_cases h2 : j ∈ S.val
        · simp [h1, h2, (div_pos hx0 hp0).ne']
        · simp [h1, h2, hlog1]
        · simp [h1, h2, hlog2]
        · simp [h1, h2, (div_pos hx1 hp1).ne']
      have hz (i j : ι) (hi : i ≠ i₀) (hj : j ≠ i₀) : swapLog P i j S = 0 := by
        rw [hratio]
        have : w (sliceSwap i j S) = w S := by
          dsimp only [w]
          simp only [hmem, Equiv.swap_apply_of_ne_of_ne hi.symm hj.symm]
        rw [this, div_self (hw S).ne', log_one]
      have hs (i j : ι) : swapLog P i j S = swapLog P j i S := by
        simp only [swapLog, sliceSwap_comm i j]
      have hself : swapLog P i₀ i₀ S = 0 := swapLog_eq_zero hP _ _ _ Iff.rfl
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have h3 : ∑ i ∈ univ.erase i₀, ∑ j, swapLog P i j S =
          ∑ i ∈ univ.erase i₀, swapLog P i₀ i S := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.sum_eq_single i₀ (fun j _ hj => hz i j (Finset.ne_of_mem_erase hi) hj) (by simp),
          hs]
      rw [h3, Finset.sum_erase univ (f := fun i => swapLog P i₀ i S) hself, two_mul]
      simp_rw [h0]
    have hE := swapEnergy_eq_swapLog (P := P)
    simp_rw [hrow] at hE
    have hmass : siteMass P i₀ = x := by
      unfold siteMass
      have e (S : SliceOn ι k) : (if i₀ ∈ S.val then P.pmf S else 0) =
          U.pmf S * (if i₀ ∈ S.val then x / p else 0) := by
        change (if i₀ ∈ S.val then U.pmf S * w S else 0) = _
        dsimp only [w]; split_ifs <;> simp
      simp_rw [e]
      rw [hsplit]; field_simp; ring
    have hfl : ∑ S, P.pmf S * (2 * ∑ j, (if i₀ ∈ S.val ∧ j ∉ S.val then R else
        if j ∈ S.val ∧ i₀ ∉ S.val then -R else 0)) =
        2 * R * (∑ j, siteFlux P i₀ j - ∑ j, siteFlux P j i₀) := by
      unfold siteFlux
      rw [Finset.sum_comm (f := fun j (S : SliceOn ι k) => if i₀ ∈ S.val ∧ j ∉ S.val then P.pmf S else 0),
        Finset.sum_comm (f := fun j (S : SliceOn ι k) => if j ∈ S.val ∧ i₀ ∉ S.val then P.pmf S else 0),
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h1 : i₀ ∈ S.val <;> by_cases h2 : j ∈ S.val <;> simp [h1, h2] <;> ring
    rw [hfl, sum_siteFlux_row, sum_siteFlux_col, hmass] at hE
    have h2n : 2 * (Fintype.card ι : ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ h2n
    rw [hE, hpdef]
    field_simp
    ring

end general

/-! ### The variational constant -/

section constant
variable {n k : ℕ}

theorem slice_nonempty (hkn : k ≤ n) : Nonempty (Slice n k) := by
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := k)
    (by simpa using hkn)
  exact ⟨⟨s, hs⟩⟩

theorem rescaledMlsi_le [Nonempty (Slice n k)] (P : ProbDist (Slice n k))
    (hP : ∀ s, 0 < P.pmf s) (hne : P ≠ uniformSlice) :
    rescaledMlsi n k ≤ swapEnergy P / klNats P uniformSlice := by
  refine csInf_le ⟨0, ?_⟩ ⟨P, hP, hne, rfl⟩
  rintro _ ⟨Q, hQ, hQne, rfl⟩
  exact div_nonneg (swapEnergy_nonneg Q hQ) (klNats_uniform_pos Q hQne).le

theorem exists_dictator_ratio [Nonempty (Slice n k)] (hk : 0 < k) (hkn : k < n) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hne : x ≠ (k : ℝ) / n) :
    ∃ P : ProbDist (Slice n k), (∀ s, 0 < P.pmf s) ∧ P ≠ uniformSlice ∧
      swapEnergy P / klNats P uniformSlice =
        (x - (k : ℝ) / n) * (logOdds x - logOdds ((k : ℝ) / n)) / binaryKL x ((k : ℝ) / n) := by
  obtain ⟨P, hP, h1, h2⟩ := exists_dictator_law (ι := Fin n) hk (by simpa using hkn) hx
  rw [Fintype.card_fin] at h1 h2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hk.trans hkn
  refine ⟨P, hP, ?_, by rw [h1, h2]⟩
  rintro rfl
  have h3 : klNats (uniformSlice : ProbDist (Slice n k)) uniformSlice = 0 := by
    refine Finset.sum_eq_zero fun S _ => ?_
    rw [div_self (uniformSlice_pos S).ne', log_one, mul_zero]
  have h4 := binaryKL_pos hx (q := (k : ℝ) / n)
    ⟨div_pos (by exact_mod_cast hk) hn0, (div_lt_one hn0).mpr (by exact_mod_cast hkn)⟩ hne
  linarith

/-- Lemma 1 (single-coordinate upper bound). -/
theorem rescaledMlsi_le_dictatorConstant [Nonempty (Slice n k)] (hk : 0 < k) (hkn : k < n) :
    rescaledMlsi n k ≤ dictatorConstant ((k : ℝ) / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hk.trans hkn
  refine le_dictatorConstant
    ⟨div_pos (by exact_mod_cast hk) hn0, (div_lt_one hn0).mpr (by exact_mod_cast hkn)⟩
    fun x hx hne => ?_
  obtain ⟨P, hP, hPne, h⟩ := exists_dictator_ratio hk hkn hx hne
  rw [← h]
  exact rescaledMlsi_le P hP hPne

theorem le_rescaledMlsi [Nonempty (Slice n k)] (hk : 0 < k) (hkn : k < n) {b : ℝ}
    (h : ∀ P : ProbDist (Slice n k), (∀ s, 0 < P.pmf s) →
      b * klNats P uniformSlice ≤ swapEnergy P) : b ≤ rescaledMlsi n k := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hk.trans hkn
  have hp0 : 0 < (k : ℝ) / n := div_pos (by exact_mod_cast hk) hn0
  have hp1 : (k : ℝ) / n < 1 := (div_lt_one hn0).mpr (by exact_mod_cast hkn)
  apply le_csInf
  · obtain ⟨P, hP, hne, _⟩ := exists_dictator_ratio hk hkn (x := (k : ℝ) / n / 2)
      ⟨by positivity, by linarith⟩ (by linarith)
    exact ⟨_, P, hP, hne, rfl⟩
  · rintro _ ⟨P, hP, hne, rfl⟩
    exact (le_div_iff₀ (klNats_uniform_pos P hne)).mpr (h P hP)

/-- `n ρ₀(n,k)` is the infimum of `I_n(ν) / D(ν‖μ)` over positive nonuniform laws. -/
theorem mul_mlsiConstant [Nonempty (Slice n k)] (hn : 0 < n) :
    (n : ℝ) * mlsiConstant n k = rescaledMlsi n k := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set N : ℝ := (Fintype.card (Slice n k) : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  -- the ratio for `f = Z P`
  have key (P : ProbDist (Slice n k)) (hP : ∀ s, 0 < P.pmf s) (Z : ℝ) (hZ : 0 < Z) :
      (n : ℝ) * (dirichletForm (fun S => Z * P.pmf S) (fun S => log (Z * P.pmf S)) /
        sliceEnt (fun S => Z * P.pmf S)) = swapEnergy P / klNats P uniformSlice := by
    have e1 : dirichletForm (fun S => Z * P.pmf S) (fun S => log (Z * P.pmf S)) =
        Z / N * (swapEnergy P / n) := by
      have h1 := swapEnergy_eq_exchange P hP
      rw [Fintype.card_fin] at h1
      unfold dirichletForm sliceMean
      rw [← hN]
      have h2 (S : Slice n k) : ∑ i ∈ S.val, ∑ j ∈ S.valᶜ,
          (Z * P.pmf (sliceSwap i j S) - Z * P.pmf S) *
            (log (Z * P.pmf (sliceSwap i j S)) - log (Z * P.pmf S)) =
          Z * ∑ i ∈ S.val, ∑ j ∈ S.valᶜ, (P.pmf (sliceSwap i j S) - P.pmf S) *
            (log (P.pmf (sliceSwap i j S)) - log (P.pmf S)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [log_mul hZ.ne' (hP _).ne', log_mul hZ.ne' (hP _).ne']
        ring
      simp_rw [h2]
      rw [← Finset.mul_sum, ← h1]
      field_simp
    have e2 : sliceEnt (fun S => Z * P.pmf S) = Z / N * klNats P uniformSlice := by
      have hm : sliceMean (fun S => Z * P.pmf S) = Z / N := by
        unfold sliceMean; rw [← Finset.mul_sum, P.sum_one, mul_one]
      unfold sliceEnt
      rw [hm]
      unfold sliceMean klNats
      rw [← hN]
      have h3 (S : Slice n k) : Z * P.pmf S * log (Z * P.pmf S) =
          Z * (P.pmf S * log (P.pmf S / (uniformSlice : ProbDist (Slice n k)).pmf S)) +
            Z * log (Z / N) * P.pmf S := by
        rw [uniformSlice_pmf, ← hN, log_mul hZ.ne' (hP S).ne', log_div hZ.ne' hN0.ne',
          log_div (hP S).ne' (by positivity), one_div, log_inv]
        ring
      simp_rw [h3]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, P.sum_one]
      field_simp
      ring
    rw [e1, e2, mul_div_mul_left _ _ (by positivity)]
    field_simp
  unfold mlsiConstant rescaledMlsi
  rw [← smul_eq_mul, ← Real.sInf_smul_of_nonneg hn0.le]
  congr 1
  ext r
  simp only [Set.mem_smul_set, Set.mem_setOf_eq, smul_eq_mul]
  constructor
  · rintro ⟨_, ⟨f, hf, hnc, rfl⟩, rfl⟩
    have hZ : 0 < ∑ S, f S := Finset.sum_pos (fun S _ => hf S) Finset.univ_nonempty
    let P : ProbDist (Slice n k) :=
      { pmf := fun S => f S / ∑ S, f S
        nonneg := fun S => (div_pos (hf S) hZ).le
        sum_one := by rw [← Finset.sum_div, div_self hZ.ne'] }
    have hfP : f = fun S => (∑ S, f S) * P.pmf S := by
      funext S; exact (mul_div_cancel₀ _ hZ.ne').symm
    refine ⟨P, fun S => div_pos (hf S) hZ, fun h => hnc ⟨(∑ S, f S) * (1 / N), fun S => ?_⟩, ?_⟩
    · have h2 := congrFun hfP S
      rw [h2, h, uniformSlice_pmf]
    · have h5 := key P (fun S => div_pos (hf S) hZ) _ hZ
      have hfS : ∀ S, (∑ S, f S) * P.pmf S = f S := fun S => (congrFun hfP S).symm
      simp only [hfS] at h5
      exact h5
  · rintro ⟨P, hP, hne, rfl⟩
    refine ⟨_, ⟨fun S => 1 * P.pmf S, fun S => by simpa using hP S, ?_, rfl⟩, key P hP 1 one_pos⟩
    rintro ⟨c, hc⟩
    apply hne
    have h1 : N * c = 1 := by
      rw [← P.sum_one, hN]
      simp_rw [show ∀ S, P.pmf S = c from fun S => by simpa using hc S]
      simp
    have h2 : P.pmf = (uniformSlice : ProbDist (Slice n k)).pmf := by
      funext S
      rw [uniformSlice_pmf, ← hN, eq_div_iff hN0.ne', ← h1]
      have : 1 * P.pmf S = c := hc S
      rw [one_mul] at this
      rw [this]; ring
    cases P
    simp only [uniformSlice, ProbDist.uniform] at h2 ⊢
    congr

theorem dense_constant_lt : 4 + 256 / 3 + 272 + 272 * √2 < (746 : ℝ) := by
  have h : √2 < 1.41421357 := by
    rw [sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- The ratio form of the dense lower bound, stated for `R(n,k)`. -/
theorem rescaledMlsi_dense_ratio [Nonempty (Slice n k)] (hk : 0 < k) (hkn : k < n) :
    dictatorConstant ((k : ℝ) / n) / (1 + 746 / √((min k (n - k) : ℕ) : ℝ)) ≤
      rescaledMlsi n k := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hk.trans hkn
  have hp : (k : ℝ) / n ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by exact_mod_cast hk) hn0, (div_lt_one hn0).mpr (by exact_mod_cast hkn)⟩
  set ks := min k (n - k) with hks
  have hks0 : 0 < ks := by omega
  have hs : 0 < √(ks : ℝ) := sqrt_pos.mpr (by exact_mod_cast hks0)
  set c := dictatorConstant ((k : ℝ) / n)
  have hc1 : 1 ≤ c := one_le_dictatorConstant hp
  set C : ℝ := 4 + 256 / 3 + 272 + 272 * √2 with hC
  have hC0 : 0 < C := by positivity
  have hbound : c / (1 + C / √(ks : ℝ)) ≤ rescaledMlsi n k := by
    refine le_rescaledMlsi hk hkn fun P hP => ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm (swapEnergy P)]
    rcases le_total (2 * k) n with h | h
    · have h1 := dense_bound hP hk (by rw [Fintype.card_fin]; exact h)
      rw [Fintype.card_fin] at h1
      rw [hks, min_eq_left (by omega)]
      exact h1
    · obtain ⟨hne, Q, hQ, h2, h3⟩ := exists_complement_law (ι := Fin n)
        (by rw [Fintype.card_fin]; omega) P hP
      have h1 := dense_bound hQ (by rw [Fintype.card_fin]; omega)
        (by rw [Fintype.card_fin]; omega)
      rw [h2, h3, Fintype.card_fin] at h1
      have h4 : ((n - k : ℕ) : ℝ) / n = 1 - (k : ℝ) / n := by
        rw [Nat.cast_sub hkn.le]; field_simp
      rw [h4, dictatorConstant_one_sub hp] at h1
      rw [hks, min_eq_right (by omega)]
      exact h1
  refine le_trans ?_ hbound
  have h746 : C / √(ks : ℝ) ≤ 746 / √(ks : ℝ) :=
    div_le_div_of_nonneg_right dense_constant_lt.le hs.le
  exact div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)

/-- Theorem 1(a), stated for `R(n,k)`. -/
theorem rescaledMlsi_dense [Nonempty (Slice n k)] (hk : 0 < k) (hkn : k < n) :
    0 ≤ dictatorConstant ((k : ℝ) / n) - rescaledMlsi n k ∧
    dictatorConstant ((k : ℝ) / n) - rescaledMlsi n k ≤ 1492 / √((min k (n - k) : ℕ) : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hk.trans hkn
  have hp : (k : ℝ) / n ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by exact_mod_cast hk) hn0, (div_lt_one hn0).mpr (by exact_mod_cast hkn)⟩
  refine ⟨sub_nonneg.mpr (rescaledMlsi_le_dictatorConstant hk hkn), ?_⟩
  have hbound := rescaledMlsi_dense_ratio hk hkn
  have hks0 : 0 < min k (n - k) := by omega
  have hs : 0 < √((min k (n - k) : ℕ) : ℝ) := sqrt_pos.mpr (by exact_mod_cast hks0)
  set s := √((min k (n - k) : ℕ) : ℝ)
  set c := dictatorConstant ((k : ℝ) / n)
  have hc2 : c ≤ 2 := dictatorConstant_le_two hp
  have h1 : c - c / (1 + 746 / s) ≤ 1492 / s := by
    have h2 : 0 < 746 / s := by positivity
    have h3 : c - c / (1 + 746 / s) = c * ((746 / s) / (1 + 746 / s)) := by
      field_simp; ring
    rw [h3, show 1492 / s = 2 * (746 / s) by ring]
    exact mul_le_mul hc2 (div_le_self h2.le (by linarith)) (by positivity) (by norm_num)
  linarith

/-- Theorem 1(a) for `n ρ₀(n,k)`, as printed. -/
theorem theorem1a (hk : 1 ≤ k) (hkn : k ≤ n - 1) (hn : 2 ≤ n) :
    dictatorConstant ((k : ℝ) / n) / (1 + 746 / √((min k (n - k) : ℕ) : ℝ)) ≤
      n * mlsiConstant n k ∧
    0 ≤ dictatorConstant ((k : ℝ) / n) - n * mlsiConstant n k ∧
    dictatorConstant ((k : ℝ) / n) - n * mlsiConstant n k ≤
      1492 / √((min k (n - k) : ℕ) : ℝ) := by
  haveI := slice_nonempty (n := n) (k := k) (by omega)
  rw [mul_mlsiConstant (by omega)]
  exact ⟨rescaledMlsi_dense_ratio (by omega) (by omega),
    rescaledMlsi_dense (by omega) (by omega)⟩

end constant

end InfoTheory.PaperProofs.BooleanSliceSharpMlsi
