import InfoTheory.PaperProofs.BooleanSliceSharpMlsiSupport.Constant

/-! Lemma 6 and Theorem 1(b): listing the occupied sites in uniformly random order. -/

namespace InfoTheory.PaperProofs.BooleanSliceSharpMlsi

open Finset Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}

/-- Pairs (set, element) are pairs (set without the element, element). -/
theorem sum_powersetCard_insert (j : ℕ) (G : Finset ι → ι → ℝ) :
    ∑ A ∈ powersetCard (j + 1) (univ : Finset ι), ∑ i ∈ A, G A i =
      ∑ B ∈ powersetCard j (univ : Finset ι), ∑ i ∈ Bᶜ, G (insert i B) i := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun (p : Sigma fun _ : Finset ι => ι) _ => ⟨p.1.erase p.2, p.2⟩)
    (fun (p : Sigma fun _ : Finset ι => ι) _ => ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨U, i⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_compl, Finset.mem_erase] at h ⊢
    refine ⟨?_, by simp⟩
    rw [Finset.card_erase_of_mem h.2, h.1, Nat.add_sub_cancel]
  · rintro ⟨V, i⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_compl] at h ⊢
    exact ⟨by rw [Finset.card_insert_of_notMem h.2, h.1], Finset.mem_insert_self _ _⟩
  · rintro ⟨U, i⟩ h
    simp only [Finset.mem_sigma] at h
    simp [Finset.insert_erase h.2]
  · rintro ⟨V, i⟩ h
    simp only [Finset.mem_sigma, Finset.mem_compl] at h
    simp [Finset.erase_insert h.2]
  · rintro ⟨U, i⟩ h
    simp only [Finset.mem_sigma] at h
    simp [Finset.insert_erase h.2]

/-- Probability that the first `|B|` draws, in a uniformly random ordering of the occupied sites
of a state drawn from `P`, form the set `B`. -/
noncomputable def drawMass (P : ProbDist (SliceOn ι k)) (B : Finset ι) : ℝ :=
  (∑ S : SliceOn ι k, if B ⊆ S.val then P.pmf S else 0) / k.choose B.card

/-- Conditional law of the next draw given that the previous draws form the set `B`. -/
noncomputable def nextDraw (P : ProbDist (SliceOn ι k)) (B : Finset ι) (i : ι) : ℝ :=
  drawMass P (insert i B) / (((B.card : ℝ) + 1) * drawMass P B)

/-- `h_{j+1}`: expected divergence of draw `j+1` from uniform on the remaining sites. -/
noncomputable def drawInfo (P : ProbDist (SliceOn ι k)) (j : ℕ) : ℝ :=
  ∑ B ∈ powersetCard j univ, drawMass P B *
    ∑ i ∈ Bᶜ, nextDraw P B i * log (nextDraw P B i / (1 / (Bᶜ.card : ℝ)))

section
variable {P : ProbDist (SliceOn ι k)} (hP : ∀ s, 0 < P.pmf s)

/-- Divergence of the set of the first `j` draws from the uniform `j`-subset. -/
noncomputable def drawEntropy (P : ProbDist (SliceOn ι k)) (j : ℕ) : ℝ :=
  ∑ B ∈ powersetCard j univ, drawMass P B * log (drawMass P B * (Fintype.card ι).choose j)

theorem sum_drawMass_insert {B : Finset ι} (hB : B.card < k) :
    ∑ i ∈ Bᶜ, drawMass P (insert i B) = ((B.card : ℝ) + 1) * drawMass P B := by
  have h1 : ∀ i ∈ Bᶜ, drawMass P (insert i B) =
      (∑ S : SliceOn ι k, if insert i B ⊆ S.val then P.pmf S else 0) / k.choose (B.card + 1) := by
    intro i hi
    rw [drawMass, Finset.card_insert_of_notMem (Finset.mem_compl.mp hi)]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_div, Finset.sum_comm]
  have h2 (S : SliceOn ι k) : (∑ i ∈ Bᶜ, if insert i B ⊆ S.val then P.pmf S else 0) =
      ((k : ℝ) - B.card) * (if B ⊆ S.val then P.pmf S else 0) := by
    by_cases h : B ⊆ S.val
    · simp only [Finset.insert_subset_iff, h, and_true, if_true]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have : Bᶜ.filter (· ∈ S.val) = S.val \ B := by ext x; simp [and_comm]
      rw [this, Finset.card_sdiff_of_subset h, S.property, Nat.cast_sub hB.le]
    · simp [Finset.insert_subset_iff, h]
  simp_rw [h2]
  rw [← Finset.mul_sum, drawMass]
  have hch := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq k B.card)
  push_cast [Nat.cast_sub hB.le] at hch
  have c0 : (k.choose B.card : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hB.le).ne'
  have c1 : (k.choose (B.card + 1) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hB).ne'
  field_simp
  linear_combination (-(∑ S : SliceOn ι k, if B ⊆ S.val then P.pmf S else 0)) * hch

theorem drawMass_full {A : Finset ι} (hA : A.card = k) : drawMass P A = P.pmf ⟨A, hA⟩ := by
  unfold drawMass
  rw [hA, Nat.choose_self, Nat.cast_one, div_one, Finset.sum_eq_single ⟨A, hA⟩]
  · simp
  · intro S _ hS
    rw [ite_eq_right]
    intro h
    exact hS (Subtype.ext (Finset.eq_of_subset_of_card_le h (by rw [S.property, hA])).symm)
  · simp

theorem drawMass_empty : drawMass P ∅ = 1 := by
  simp [drawMass, P.sum_one]

theorem drawEntropy_zero : drawEntropy P 0 = 0 := by
  simp [drawEntropy, drawMass_empty]

include hP

theorem drawMass_pos (hkn : k ≤ Fintype.card ι) {B : Finset ι} (hB : B.card ≤ k) :
    0 < drawMass P B := by
  obtain ⟨S, hBS, _, hS⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ B) hB
    (by simpa using hkn)
  refine div_pos (Finset.sum_pos' (fun S _ => by split_ifs; exacts [P.nonneg S, le_rfl])
    ⟨⟨S, hS⟩, Finset.mem_univ _, by simp [hBS, hP]⟩) (by exact_mod_cast Nat.choose_pos hB)

theorem drawEntropy_full [Nonempty (SliceOn ι k)] : drawEntropy P k = klNats P uniformSlice := by
  unfold drawEntropy klNats
  rw [← Finset.sum_attach]
  refine Finset.sum_bij' (fun A _ => (⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩ : SliceOn ι k))
    (fun S _ => ⟨S.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.property⟩⟩)
    (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_attach _ _) (fun _ _ => rfl)
    (fun _ _ => rfl) ?_
  intro A _
  rw [drawMass_full (Finset.mem_powersetCard.mp A.2).2, uniformSlice_pmf, card_sliceOn hP,
    div_div_eq_mul_div, div_one]

/-- `h_{j+1} = D_{j+1} - D_j`. -/
theorem drawInfo_eq (hkn : k ≤ Fintype.card ι) {j : ℕ} (hj : j < k) :
    drawInfo P j = drawEntropy P (j + 1) - drawEntropy P j := by
  set n := Fintype.card ι with hn
  have hjr : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hnj : (0 : ℝ) < (n : ℝ) - j := by
    have : (j : ℝ) < n := by exact_mod_cast hj.trans_le hkn
    linarith
  have c0 : (0 : ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos (by omega)
  have c1 : (0 : ℝ) < n.choose (j + 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have hch : (n.choose (j + 1) : ℝ) * ((j : ℝ) + 1) = n.choose j * ((n : ℝ) - j) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n j)
    push_cast [Nat.cast_sub (show j ≤ n by omega)] at h
    exact h
  have h1 : drawEntropy P (j + 1) = ∑ B ∈ powersetCard j univ, ∑ i ∈ Bᶜ,
      drawMass P (insert i B) / ((j : ℝ) + 1) *
        log (drawMass P (insert i B) * n.choose (j + 1)) := by
    rw [← sum_powersetCard_insert j fun A _ => drawMass P A / ((j : ℝ) + 1) *
        log (drawMass P A * n.choose (j + 1))]
    refine Finset.sum_congr rfl fun A hA => ?_
    change drawMass P A * log (drawMass P A * (n.choose (j + 1) : ℝ)) = _
    rw [Finset.sum_const, (Finset.mem_powersetCard.mp hA).2, nsmul_eq_mul]
    push_cast
    field_simp
  rw [h1, drawEntropy, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun B hB => ?_
  have hBc := (Finset.mem_powersetCard.mp hB).2
  have hBk : B.card < k := by omega
  have hz := drawMass_pos hP hkn hBk.le
  have hs := sum_drawMass_insert (P := P) hBk
  rw [hBc] at hs
  have e : drawMass P B * log (drawMass P B * n.choose j) =
      ∑ i ∈ Bᶜ, drawMass P (insert i B) / ((j : ℝ) + 1) * log (drawMass P B * n.choose j) := by
    rw [← Finset.sum_mul, ← Finset.sum_div, hs]; field_simp
  rw [e, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hu := drawMass_pos hP hkn (B := insert i B) (by
    rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hi)]; omega)
  have hcc : (Bᶜ.card : ℝ) = (n : ℝ) - j := by
    rw [Finset.card_compl, hBc, Nat.cast_sub (by omega)]
  have harg : nextDraw P B i / (1 / (Bᶜ.card : ℝ)) =
      (drawMass P (insert i B) * n.choose (j + 1)) / (drawMass P B * n.choose j) := by
    rw [nextDraw, hcc, hBc]
    field_simp
    linear_combination (-(1 : ℝ)) * hch
  rw [harg, log_div (by positivity) (by positivity), nextDraw, hBc]
  field_simp

/-- Lemma 6(a), chain rule: `H = ∑ h_j`. -/
theorem sum_drawInfo [Nonempty (SliceOn ι k)] (hkn : k ≤ Fintype.card ι) :
    klNats P uniformSlice = ∑ j ∈ range k, drawInfo P j := by
  rw [Finset.sum_congr rfl fun j hj => drawInfo_eq hP hkn (Finset.mem_range.mp hj),
    Finset.sum_range_sub, drawEntropy_zero, drawEntropy_full hP, sub_zero]

/-- Lemma 6(a), monotonicity: `h_{j+1} ≤ h_{j+2}`. -/
theorem drawInfo_mono (hkn : k ≤ Fintype.card ι) {j : ℕ} (hj : j + 1 < k) :
    drawInfo P j ≤ drawInfo P (j + 1) := by
  set n := Fintype.card ι with hn
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hj2 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  have hM1 : (0 : ℝ) < (n : ℝ) - j - 1 := by
    have : ((j + 1 : ℕ) : ℝ) < n := by exact_mod_cast hj.trans_le hkn
    push_cast at this; linarith
  have h1 : drawInfo P (j + 1) = ∑ B ∈ powersetCard j univ, ∑ a ∈ Bᶜ, (drawMass P (insert a B) *
      ∑ b ∈ (insert a B)ᶜ, nextDraw P (insert a B) b *
        log (nextDraw P (insert a B) b / (1 / ((insert a B)ᶜ.card : ℝ)))) / ((j : ℝ) + 1) := by
    rw [← sum_powersetCard_insert j fun A _ => (drawMass P A * ∑ b ∈ Aᶜ, nextDraw P A b *
        log (nextDraw P A b / (1 / (Aᶜ.card : ℝ)))) / ((j : ℝ) + 1)]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [Finset.sum_const, (Finset.mem_powersetCard.mp hA).2, nsmul_eq_mul]
    push_cast
    exact (mul_div_cancel₀ _ hj1.ne').symm
  rw [h1]
  refine Finset.sum_le_sum fun B hB => ?_
  have hBc := (Finset.mem_powersetCard.mp hB).2
  set z := drawMass P B with hz
  have hz0 : 0 < z := drawMass_pos hP hkn (by omega)
  let u : ι → ℝ := fun a => drawMass P (insert a B) / ((j : ℝ) + 1)
  let t : ι → ι → ℝ := fun a b => drawMass P (insert b (insert a B)) / (((j : ℝ) + 1) * ((j : ℝ) + 2))
  set M : ℝ := (n : ℝ) - j with hM
  have hM0 : 0 < M := by linarith
  have hcardi : ∀ a ∈ Bᶜ, (insert a B).card = j + 1 := fun a ha => by
    rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp ha), hBc]
  have hu0 : ∀ a ∈ Bᶜ, 0 < u a := fun a ha =>
    div_pos (drawMass_pos hP hkn (by rw [hcardi a ha]; omega)) hj1
  have ht0 : ∀ a ∈ Bᶜ, ∀ b ∈ (insert a B)ᶜ, 0 < t a b := fun a ha b hb =>
    div_pos (drawMass_pos hP hkn (by
      rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hb), hcardi a ha]; omega))
      (by positivity)
  have hsu : ∑ a ∈ Bᶜ, u a = z := by
    have := sum_drawMass_insert (P := P) (B := B) (by omega)
    rw [hBc] at this
    rw [← Finset.sum_div, this]; field_simp
    rfl
  have hst : ∀ a ∈ Bᶜ, ∑ b ∈ (insert a B)ᶜ, t a b = u a := by
    intro a ha
    have := sum_drawMass_insert (P := P) (B := insert a B) (by rw [hcardi a ha]; omega)
    rw [hcardi a ha] at this
    dsimp only [t, u]
    rw [← Finset.sum_div, this]; push_cast; field_simp; ring
  have hcompl : ∀ a, (insert a B)ᶜ = Bᶜ.erase a := fun a => by
    ext x; simp [not_or]
  have hcc : (Bᶜ.card : ℝ) = M := by
    rw [Finset.card_compl, hBc, Nat.cast_sub (by omega)]
  have hcc' : ∀ a ∈ Bᶜ, ((insert a B)ᶜ.card : ℝ) = M - 1 := fun a ha => by
    rw [hcompl, Finset.card_erase_of_mem ha, Nat.cast_sub (Finset.card_pos.mpr ⟨a, ha⟩), hcc]
    simp
  -- left side as a sum over ordered pairs
  have hL : z * ∑ i ∈ Bᶜ, nextDraw P B i * log (nextDraw P B i / (1 / (Bᶜ.card : ℝ))) =
      ∑ a ∈ Bᶜ, ∑ b ∈ Bᶜ.erase a, t a b * log (u b * M / z) := by
    have e1 : z * ∑ i ∈ Bᶜ, nextDraw P B i * log (nextDraw P B i / (1 / (Bᶜ.card : ℝ))) =
        ∑ b ∈ Bᶜ, u b * log (u b * M / z) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      have e2 : nextDraw P B b = u b / z := by
        rw [nextDraw, hBc, ← hz]; dsimp only [u]; field_simp
      rw [e2, hcc]
      have e3 : u b / z / (1 / M) = u b * M / z := by field_simp
      rw [e3]; field_simp
    have hsymm : ∀ a b, t a b = t b a := fun a b => by
      dsimp only [t]; rw [Finset.insert_comm]
    rw [e1]
    have e4 : ∑ a ∈ Bᶜ, ∑ b ∈ Bᶜ.erase a, t a b * log (u b * M / z) =
        ∑ b ∈ Bᶜ, ∑ a ∈ Bᶜ.erase b, t a b * log (u b * M / z) := by
      apply Finset.sum_comm'
      intro a b
      simp only [Finset.mem_erase]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h2.symm, h1⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h2, h1.symm, h3⟩
    rw [e4]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [← Finset.sum_mul]
    simp_rw [fun a => hsymm a b]
    rw [← hcompl b, hst b hb]
  have hR : ∑ a ∈ Bᶜ, (drawMass P (insert a B) *
      ∑ b ∈ (insert a B)ᶜ, nextDraw P (insert a B) b *
        log (nextDraw P (insert a B) b / (1 / ((insert a B)ᶜ.card : ℝ)))) / ((j : ℝ) + 1) =
      ∑ a ∈ Bᶜ, ∑ b ∈ Bᶜ.erase a, t a b * log (t a b * (M - 1) / u a) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← hcompl a, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hua := hu0 a ha
    have hD : drawMass P (insert a B) = ((j : ℝ) + 1) * u a := by dsimp only [u]; field_simp
    have hD2 : drawMass P (insert b (insert a B)) = ((j : ℝ) + 1) * ((j : ℝ) + 2) * t a b := by
      dsimp only [t]; field_simp
    have e2 : nextDraw P (insert a B) b = t a b / u a := by
      rw [nextDraw, hcardi a ha, hD, hD2]; push_cast; field_simp; ring
    rw [e2, hcc' a ha, hD]
    have hM1' : M - 1 ≠ 0 := by rw [hM]; exact hM1.ne'
    have e3 : t a b / u a / (1 / (M - 1)) = t a b * (M - 1) / u a := by field_simp
    rw [e3]; field_simp
  change z * _ ≤ _
  rw [hL, hR]
  have hM1' : 0 < M - 1 := by rw [hM]; exact hM1
  have hkey : ∀ a ∈ Bᶜ, ∀ b ∈ Bᶜ.erase a,
      t a b - u a * u b * (M / (z * (M - 1))) ≤
        t a b * log (t a b * (M - 1) / u a) - t a b * log (u b * M / z) := by
    intro a ha b hb
    have h1 := hu0 a ha
    have h2 := hu0 b (Finset.mem_of_mem_erase hb)
    have h3 := ht0 a ha b (by rw [hcompl]; exact hb)
    rw [← mul_sub, ← log_div (by positivity) (by positivity)]
    have h4 := one_sub_inv_le_log_of_pos
      (show 0 < t a b * (M - 1) / u a / (u b * M / z) by positivity)
    have h5 := mul_le_mul_of_nonneg_left h4 h3.le
    refine le_trans (le_of_eq ?_) h5
    field_simp
  have hsum := Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hkey a ha b hb
  simp_rw [Finset.sum_sub_distrib] at hsum
  have hts : ∑ a ∈ Bᶜ, ∑ b ∈ Bᶜ.erase a, t a b = z := by
    rw [← hsu]
    exact Finset.sum_congr rfl fun a ha => by rw [← hcompl a]; exact hst a ha
  have huu : ∑ a ∈ Bᶜ, ∑ b ∈ Bᶜ.erase a, u a * u b * (M / (z * (M - 1))) =
      (z ^ 2 - ∑ a ∈ Bᶜ, u a ^ 2) * (M / (z * (M - 1))) := by
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    congr 1
    have : ∀ a ∈ Bᶜ, u a * ∑ b ∈ Bᶜ.erase a, u b = u a * z - u a ^ 2 := fun a ha => by
      rw [Finset.sum_erase_eq_sub ha, hsu]; ring
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.sum_mul, hsu]; ring
  have hcs : z ^ 2 ≤ M * ∑ a ∈ Bᶜ, u a ^ 2 := by
    rw [← hsu, ← hcc]; exact sq_sum_le_card_mul_sum_sq
  rw [hts, huu] at hsum
  have hfin : (z ^ 2 - ∑ a ∈ Bᶜ, u a ^ 2) * (M / (z * (M - 1))) ≤ z := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  linarith

theorem drawInfo_le_last (hkn : k ≤ Fintype.card ι) {j : ℕ} (hj : j < k) :
    drawInfo P j ≤ drawInfo P (k - 1) := by
  have h (d : ℕ) : j + d < k → drawInfo P j ≤ drawInfo P (j + d) := by
    induction d with
    | zero => intro _; rfl
    | succ d ih => intro hd; exact (ih (by omega)).trans (drawInfo_mono hP hkn (by omega))
  have := h (k - 1 - j) (by omega)
  rwa [show j + (k - 1 - j) = k - 1 by omega] at this

/-- Lemma 6(a), conclusion: `h_k ≥ H / k`. -/
theorem le_last_drawInfo [Nonempty (SliceOn ι k)] (hkn : k ≤ Fintype.card ι) (hk : 0 < k) :
    klNats P uniformSlice / k ≤ drawInfo P (k - 1) := by
  rw [div_le_iff₀ (by exact_mod_cast hk), sum_drawInfo hP hkn]
  have := Finset.sum_le_card_nsmul (range k) (drawInfo P) (drawInfo P (k - 1))
    fun j hj => drawInfo_le_last hP hkn (Finset.mem_range.mp hj)
  rw [Finset.card_range, nsmul_eq_mul] at this
  linarith

/-- Lemma 6(b): the last-draw identity. -/
theorem last_draw_identity (hk : 0 < k) (hkn : k < Fintype.card ι) :
    swapEnergy P = (k : ℝ) * ((Fintype.card ι : ℝ) - k + 1) / Fintype.card ι *
      ∑ B ∈ powersetCard (k - 1) univ, drawMass P B *
        ((∑ i ∈ Bᶜ, nextDraw P B i * log (nextDraw P B i / (1 / (Bᶜ.card : ℝ)))) +
          ∑ i ∈ Bᶜ, 1 / (Bᶜ.card : ℝ) * log (1 / (Bᶜ.card : ℝ) / nextDraw P B i)) := by
  set n := Fintype.card ι with hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hk.trans hkn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set N : ℝ := (n : ℝ) - k + 1 with hN
  have hN0 : 0 < N := by
    have : (k : ℝ) < n := by exact_mod_cast hkn
    linarith
  -- the energy as a sum over (B, i, j)
  have h1 : 2 * (n : ℝ) * swapEnergy P = ∑ B ∈ powersetCard (k - 1) univ, ∑ i ∈ Bᶜ,
      ∑ j ∈ Bᶜ, (drawMass P (insert j B) - drawMass P (insert i B)) *
        (log (drawMass P (insert j B)) - log (drawMass P (insert i B))) := by
    rw [swapEnergy_eq_exchange P hP]
    let G : Finset ι → ι → ℝ := fun A i => ∑ j ∈ Aᶜ,
      (drawMass P (insert j (A.erase i)) - drawMass P A) *
        (log (drawMass P (insert j (A.erase i))) - log (drawMass P A))
    have e1 : ∑ S : SliceOn ι k, ∑ i ∈ S.val, ∑ j ∈ S.valᶜ,
        (P.pmf (sliceSwap i j S) - P.pmf S) *
          (log (P.pmf (sliceSwap i j S)) - log (P.pmf S)) =
        ∑ A ∈ powersetCard (k - 1 + 1) univ, ∑ i ∈ A, G A i := by
      rw [show k - 1 + 1 = k by omega, ← Finset.sum_attach (powersetCard k univ)]
      refine Finset.sum_bij' (fun S _ => ⟨S.val, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, S.property⟩⟩)
        (fun A _ => (⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩ : SliceOn ι k))
        (fun _ _ => Finset.mem_attach _ _) (fun _ _ => Finset.mem_univ _) (fun _ _ => rfl)
        (fun _ _ => rfl) ?_
      intro S _
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_compl.mp hj
      have hval : (sliceSwap i j S).val = insert j (S.val.erase i) := by
        have hij : i ≠ j := fun h => hj' (h ▸ hi)
        ext x
        change x ∈ S.val.map (Equiv.swap i j).toEmbedding ↔ _
        rw [Finset.mem_map_equiv, Equiv.symm_swap]
        rcases eq_or_ne x i with rfl | hx
        · rw [Equiv.swap_apply_left]; simp [hj', hij]
        rcases eq_or_ne x j with rfl | hx'
        · rw [Equiv.swap_apply_right]; simp [hi]
        · rw [Equiv.swap_apply_of_ne_of_ne hx hx']; simp [hx, hx']
      have e2 : drawMass P (insert j (S.val.erase i)) = P.pmf (sliceSwap i j S) := by
        rw [← hval, drawMass_full (sliceSwap i j S).property]
      dsimp only
      rw [e2, drawMass_full S.property]
    rw [e1, sum_powersetCard_insert]
    refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun i hi => ?_
    have hiB := Finset.mem_compl.mp hi
    dsimp only [G]
    rw [Finset.erase_insert hiB, show (insert i B)ᶜ = Bᶜ.erase i by ext x; simp [not_or]]
    exact Finset.sum_erase _ (by ring)
  have h2 : swapEnergy P = (∑ B ∈ powersetCard (k - 1) univ, ∑ i ∈ Bᶜ,
      ∑ j ∈ Bᶜ, (drawMass P (insert j B) - drawMass P (insert i B)) *
        (log (drawMass P (insert j B)) - log (drawMass P (insert i B)))) / (2 * n) := by
    rw [← h1]; field_simp
  rw [h2, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun B hB => ?_
  have hBc := (Finset.mem_powersetCard.mp hB).2
  have hcc : (Bᶜ.card : ℝ) = N := by
    rw [Finset.card_compl, hBc, hN, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  have hz := drawMass_pos hP hkn.le (B := B) (by omega)
  have hs := sum_drawMass_insert (P := P) (B := B) (by omega)
  have hBk : (B.card : ℝ) + 1 = k := by rw [hBc, Nat.cast_sub (by omega)]; push_cast; ring
  rw [hBk] at hs
  set z := drawMass P B with hzdef
  let a : ι → ℝ := fun i => drawMass P (insert i B)
  have ha : ∀ i ∈ Bᶜ, 0 < a i := fun i hi => drawMass_pos hP hkn.le (by
    rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hi), hBc]; omega)
  have hs' : ∑ i ∈ Bᶜ, a i = k * z := hs
  have e1 : ∑ i ∈ Bᶜ, ∑ j ∈ Bᶜ, (a j - a i) * (log (a j) - log (a i)) =
      2 * (N * ∑ i ∈ Bᶜ, a i * log (a i) - k * z * ∑ i ∈ Bᶜ, log (a i)) := by
    have e2 (i j : ι) : (a j - a i) * (log (a j) - log (a i)) =
        a j * log (a j) + a i * log (a i) - (a j * log (a i) + a i * log (a j)) := by ring
    simp_rw [e2, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul, hcc, hs', ← Finset.mul_sum]
    ring
  have e3 : ∑ i ∈ Bᶜ, nextDraw P B i * log (nextDraw P B i / (1 / (Bᶜ.card : ℝ))) =
      (∑ i ∈ Bᶜ, a i * log (a i)) / (k * z) + log (N / (k * z)) := by
    have : ∀ i ∈ Bᶜ, nextDraw P B i * log (nextDraw P B i / (1 / (Bᶜ.card : ℝ))) =
        a i * log (a i) / (k * z) + a i * (log (N / (k * z)) / (k * z)) := by
      intro i hi
      have hai := ha i hi
      rw [nextDraw, hBk, hcc]
      change a i / (k * z) * log (a i / (k * z) / (1 / N)) = _
      rw [show a i / (k * z) / (1 / N) = a i * (N / (k * z)) by field_simp,
        log_mul hai.ne' (by positivity)]
      ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, hs']
    field_simp
  have e4 : ∑ i ∈ Bᶜ, 1 / (Bᶜ.card : ℝ) * log (1 / (Bᶜ.card : ℝ) / nextDraw P B i) =
      -(∑ i ∈ Bᶜ, log (a i)) / N - log (N / (k * z)) := by
    have : ∀ i ∈ Bᶜ, 1 / (Bᶜ.card : ℝ) * log (1 / (Bᶜ.card : ℝ) / nextDraw P B i) =
        -log (a i) / N - log (N / (k * z)) / N := by
      intro i hi
      have hai := ha i hi
      rw [nextDraw, hBk, hcc]
      change 1 / N * log (1 / N / (a i / (k * z))) = _
      rw [show 1 / N / (a i / (k * z)) = (a i * (N / (k * z)))⁻¹ by field_simp, log_inv,
        log_mul hai.ne' (by positivity)]
      ring
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_neg_distrib,
      Finset.sum_const, nsmul_eq_mul, hcc]
    field_simp
  change (∑ i ∈ Bᶜ, ∑ j ∈ Bᶜ, (a j - a i) * (log (a j) - log (a i))) / (2 * n) = _
  rw [e1, e3, e4]
  field_simp
  ring

/-- The sparse lower bound for one law. -/
theorem sparse_bound [Nonempty (SliceOn ι k)] (hk : 0 < k) (hkn : k < Fintype.card ι) :
    ((Fintype.card ι : ℝ) - k + 1) / Fintype.card ι *
      (1 + 1 / (1 + log ((Fintype.card ι : ℝ) - k + 1))) * klNats P uniformSlice ≤
        swapEnergy P := by
  set n := Fintype.card ι with hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hk.trans hkn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set N : ℝ := (n : ℝ) - k + 1 with hN
  have hN1 : 1 ≤ N := by
    have : (k : ℝ) < n := by exact_mod_cast hkn
    linarith
  have hL : 0 < 1 + log N := by linarith [log_nonneg hN1]
  have hlast := le_last_drawInfo hP hkn.le hk
  have hid := last_draw_identity hP hk hkn
  rw [← hn, ← hN] at hid
  have hrev : drawInfo P (k - 1) * (1 + 1 / (1 + log N)) ≤
      ∑ B ∈ powersetCard (k - 1) univ, drawMass P B *
        ((∑ i ∈ Bᶜ, nextDraw P B i * log (nextDraw P B i / (1 / (Bᶜ.card : ℝ)))) +
          ∑ i ∈ Bᶜ, 1 / (Bᶜ.card : ℝ) * log (1 / (Bᶜ.card : ℝ) / nextDraw P B i)) := by
    rw [drawInfo, Finset.sum_mul]
    refine Finset.sum_le_sum fun B hB => ?_
    have hBc := (Finset.mem_powersetCard.mp hB).2
    have hcc : (Bᶜ.card : ℝ) = N := by
      rw [Finset.card_compl, hBc, hN, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; ring
    have hz := drawMass_pos hP hkn.le (B := B) (by omega)
    have hs := sum_drawMass_insert (P := P) (B := B) (by omega)
    have hpos : ∀ i ∈ Bᶜ, 0 < nextDraw P B i := fun i hi =>
      div_pos (drawMass_pos hP hkn.le (by
        rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hi), hBc]; omega)) (by positivity)
    haveI : Nonempty (Bᶜ : Finset ι) := by
      have : 0 < Bᶜ.card := by rw [Finset.card_compl, hBc]; omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp this
      exact ⟨⟨x, hx⟩⟩
    let Q : ProbDist (Bᶜ : Finset ι) :=
      { pmf := fun i => nextDraw P B i
        nonneg := fun i => (hpos i i.property).le
        sum_one := by
          rw [Finset.sum_coe_sort Bᶜ fun i => nextDraw P B i]
          unfold nextDraw
          rw [← Finset.sum_div, hs, div_self (by positivity)] }
    have h := klNats_uniform_le_reverse Q fun i => hpos i i.property
    have e1 : klNats Q ProbDist.uniform =
        ∑ i ∈ Bᶜ, nextDraw P B i * log (nextDraw P B i / (1 / (Bᶜ.card : ℝ))) := by
      rw [← Finset.sum_coe_sort Bᶜ, klNats]
      simp only [ProbDist.uniform, Fintype.card_coe]
      rfl
    have e2 : klNats ProbDist.uniform Q =
        ∑ i ∈ Bᶜ, 1 / (Bᶜ.card : ℝ) * log (1 / (Bᶜ.card : ℝ) / nextDraw P B i) := by
      rw [← Finset.sum_coe_sort Bᶜ, klNats]
      simp only [ProbDist.uniform, Fintype.card_coe]
      rfl
    rw [e1, e2, Fintype.card_coe, hcc] at h
    rw [hcc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hz.le
    rw [mul_add, mul_one, mul_one_div]
    refine add_le_add le_rfl ((div_le_iff₀ hL).mpr ?_)
    linarith
  rw [hid]
  have h1 : klNats P uniformSlice ≤ k * drawInfo P (k - 1) := by
    rw [div_le_iff₀ hk0] at hlast; linarith
  have h2 : 0 ≤ 1 + 1 / (1 + log N) := by positivity
  calc _ ≤ N / n * (1 + 1 / (1 + log N)) * (k * drawInfo P (k - 1)) := by gcongr
    _ = k * N / n * (drawInfo P (k - 1) * (1 + 1 / (1 + log N))) := by ring
    _ ≤ _ := by gcongr

end

/-- Theorem 1(b), as printed. -/
theorem theorem1b {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) (hn : 2 ≤ n) :
    ((n - min k (n - k) + 1 : ℕ) : ℝ) / n *
      (1 + 1 / (1 + log ((n - min k (n - k) + 1 : ℕ) : ℝ))) ≤ n * mlsiConstant n k := by
  haveI := slice_nonempty (n := n) (k := k) (by omega)
  rw [mul_mlsiConstant (by omega)]
  refine le_rescaledMlsi (by omega) (by omega) fun P hP => ?_
  have hcast (r : ℕ) (hr : r ≤ n) : ((n - r + 1 : ℕ) : ℝ) = (n : ℝ) - r + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hr, Nat.cast_one]
  rcases le_total (2 * k) n with h | h
  · rw [min_eq_left (by omega), hcast k (by omega)]
    have := sparse_bound hP (by omega) (by rw [Fintype.card_fin]; omega)
    rwa [Fintype.card_fin] at this
  · obtain ⟨hne, Q, hQ, h2, h3⟩ := exists_complement_law (ι := Fin n)
      (by rw [Fintype.card_fin]; omega) P hP
    have h1 := sparse_bound hQ (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    rw [h2, h3, Fintype.card_fin] at h1
    rw [min_eq_right (by omega), hcast (n - k) (by omega)]
    exact h1

end InfoTheory.PaperProofs.BooleanSliceSharpMlsi
