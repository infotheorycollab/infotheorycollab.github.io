import InfoTheory.PaperProofs.ShannonCapacitySuperadditivitySmallestSupport.BasicTools
import InfoTheory.PaperProofs.ShannonCapacitySuperadditivitySmallestSupport.GraphTK33

/-!
# Theorem 2: 14-Vertex Superadditive Pair `G₁₄ = (T(K_{3,3}) - a₀)ᶜ`

Certifies `s* ≤ 28`, `n₀ ≤ 14`, `ϑ(G₁₄ᶜ) < 699/200`, `ϑ(G₁₄) > 2800/699 > 4`,
and strict superadditivity with `max(Θ(G₁₄), Θ(G₁₄ᶜ)) = 4`, via exact integer-scaled `LDLᵀ`
factorization of `(699/200) I₁₄ - Y₁₄`.
-/

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.ShannonCapacitySuperadditivitySmallest

open InfoTheory InfoTheory.Known
open InfoTheory.PaperProofs.ShannonUnionProductAntiflag
open WitsenhausenForestSubadditivity (haemersMinrank)

/-! ## Strict positive definiteness from lower-triangular `LDLᵀ` with positive diagonal -/

/-- A real matrix `M = L · diag(D) · Lᵀ` with lower-triangular `L` having nonzero diagonal
and strictly positive `D` is strictly positive definite. -/
theorem posDef_of_lower_ldlt {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (L : Fin n → Fin n → ℝ) (D : Fin n → ℝ)
    (hD : ∀ k, 0 < D k)
    (hdiag : ∀ i, L i i ≠ 0)
    (hlower : ∀ i j : Fin n, i < j → L i j = 0)
    (hfac : ∀ i j : Fin n, M i j = ∑ k : Fin n, L i k * D k * L j k) :
    M.PosDef := by
  have hsym : M.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, hfac i j, hfac j i]
    refine Finset.sum_congr rfl fun k _ => by ring
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hsym, fun x hx => ?_⟩
  have hquad : star x ⬝ᵥ (M *ᵥ x) = ∑ k : Fin n, D k * (∑ i : Fin n, L i k * x i) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, hfac, Finset.mul_sum]
    have h1 : ∀ k : Fin n, D k * (∑ i : Fin n, L i k * x i) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, x i * (L i k * D k * L j k * x j) := by
      intro k
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [h1]
    symm
    calc ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, x i * (L i k * D k * L j k * x j)
        = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, x i * (L i k * D k * L j k * x j) := Finset.sum_comm
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, x i * (L i k * D k * L j k * x j) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : Fin n, ∑ j : Fin n, x i * ((∑ k : Fin n, L i k * D k * L j k) * x j) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
            simp only [Finset.sum_mul, Finset.mul_sum]
  rw [hquad]
  have hne : ∃ k : Fin n, ∑ i : Fin n, L i k * x i ≠ 0 := by
    by_contra hall
    push_neg at hall
    have hzero : ∀ m : ℕ, ∀ k : Fin n, n - 1 - k.val ≤ m → x k = 0 := by
      intro m
      induction m with
      | zero =>
        intro k hk
        have hsum := hall k
        have hrest : ∀ i : Fin n, i ≠ k → L i k * x i = 0 := by
          intro i hik
          have hilt : i < k := lt_of_le_of_ne (by omega) hik
          rw [hlower i k hilt, zero_mul]
        rw [Finset.sum_eq_single k (fun i _ hi => hrest i hi) (by simp)] at hsum
        exact (mul_eq_zero.mp hsum).resolve_left (hdiag k)
      | succ m ih =>
        intro k hk
        have hsum := hall k
        have hrest : ∀ i : Fin n, i ≠ k → L i k * x i = 0 := by
          intro i hik
          rcases lt_or_gt_of_ne hik with hilt | higt
          · rw [hlower i k hilt, zero_mul]
          · have hxi : x i = 0 := ih i (by omega)
            rw [hxi, mul_zero]
        rw [Finset.sum_eq_single k (fun i _ hi => hrest i hi) (by simp)] at hsum
        exact (mul_eq_zero.mp hsum).resolve_left (hdiag k)
    exact hx (funext fun k => hzero (n - 1) k (by omega))
  obtain ⟨k0, hk0⟩ := hne
  refine Finset.sum_pos' (fun k _ => mul_nonneg (hD k).le (sq_nonneg _)) ?_
  exact ⟨k0, Finset.mem_univ k0, mul_pos (hD k0) (sq_pos_of_ne_zero hk0)⟩

/-! ## Exact integer-scaled dual certificate for `ϑ(G₁₄ᶜ) < 699/200` -/

private def Y14_200 : Fin 14 → Fin 14 → ℤ :=
![  ![200, 200, (-54 : ℤ), (-54 : ℤ), (-54 : ℤ), 200, 200, 200, (-248 : ℤ), (-248 : ℤ), (-248 : ℤ), 200, 200, 200],
  ![200, 200, (-54 : ℤ), (-54 : ℤ), (-54 : ℤ), 200, 200, 200, 200, 200, 200, (-248 : ℤ), (-248 : ℤ), (-248 : ℤ)],
  ![(-54 : ℤ), (-54 : ℤ), 200, 200, 200, (-246 : ℤ), 200, 200, (-334 : ℤ), 200, 200, (-334 : ℤ), 200, 200],
  ![(-54 : ℤ), (-54 : ℤ), 200, 200, 200, 200, (-246 : ℤ), 200, 200, (-334 : ℤ), 200, 200, (-334 : ℤ), 200],
  ![(-54 : ℤ), (-54 : ℤ), 200, 200, 200, 200, 200, (-246 : ℤ), 200, 200, (-334 : ℤ), 200, 200, (-334 : ℤ)],
  ![200, 200, (-246 : ℤ), 200, 200, 200, (-212 : ℤ), (-212 : ℤ), (-142 : ℤ), 200, 200, (-142 : ℤ), 200, 200],
  ![200, 200, 200, (-246 : ℤ), 200, (-212 : ℤ), 200, (-212 : ℤ), 200, (-142 : ℤ), 200, 200, (-142 : ℤ), 200],
  ![200, 200, 200, 200, (-246 : ℤ), (-212 : ℤ), (-212 : ℤ), 200, 200, 200, (-142 : ℤ), 200, 200, (-142 : ℤ)],
  ![(-248 : ℤ), 200, (-334 : ℤ), 200, 200, (-142 : ℤ), 200, 200, 200, (-88 : ℤ), (-88 : ℤ), (-208 : ℤ), 200, 200],
  ![(-248 : ℤ), 200, 200, (-334 : ℤ), 200, 200, (-142 : ℤ), 200, (-88 : ℤ), 200, (-88 : ℤ), 200, (-208 : ℤ), 200],
  ![(-248 : ℤ), 200, 200, 200, (-334 : ℤ), 200, 200, (-142 : ℤ), (-88 : ℤ), (-88 : ℤ), 200, 200, 200, (-208 : ℤ)],
  ![200, (-248 : ℤ), (-334 : ℤ), 200, 200, (-142 : ℤ), 200, 200, (-208 : ℤ), 200, 200, 200, (-88 : ℤ), (-88 : ℤ)],
  ![200, (-248 : ℤ), 200, (-334 : ℤ), 200, 200, (-142 : ℤ), 200, 200, (-208 : ℤ), 200, (-88 : ℤ), 200, (-88 : ℤ)],
  ![200, (-248 : ℤ), 200, 200, (-334 : ℤ), 200, 200, (-142 : ℤ), 200, 200, (-208 : ℤ), (-88 : ℤ), (-88 : ℤ), 200]]

private def L14_z : Fin 14 → Fin 14 → ℤ :=
![  ![499, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![(-200 : ℤ), 209001, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![54, 37746, 143369, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![54, 37746, (-65632 : ℤ), 54338163, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![54, 37746, (-65632 : ℤ), (-45876768 : ℤ), 8461395, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![(-200 : ℤ), (-139800 : ℤ), 95154, 2570072, 2570072, 78988613, 0, 0, 0, 0, 0, 0, 0, 0],
  ![(-200 : ℤ), (-139800 : ℤ), (-38200 : ℤ), 37240774, 2570072, 58446428, 233227264577, 0, 0, 0, 0, 0, 0, 0],
  ![(-200 : ℤ), (-139800 : ℤ), (-38200 : ℤ), (-26701800 : ℤ), 7968902, 58446428, 99183588316, 67936001, 0, 0, 0, 0, 0, 0],
  ![248, (-50200 : ℤ), 97274, (-8564520 : ℤ), (-8564520 : ℤ), (-46755210 : ℤ), (-149959411392 : ℤ), (-30647744 : ℤ), 28468525103, 0, 0, 0, 0, 0],
  ![248, (-50200 : ℤ), (-62392 : ℤ), 32947038, (-8564520 : ℤ), (-57577080 : ℤ), (-27092484738 : ℤ), (-30647744 : ℤ), 12338285768, 54885160621495, 0, 0, 0, 0],
  ![248, (-50200 : ℤ), (-62392 : ℤ), (-43612008 : ℤ), (-2100450 : ℤ), (-57577080 : ℤ), (-97708304760 : ℤ), 5141758, 12338285768, 16594994357960, 14040494005, 0, 0, 0],
  ![(-200 : ℤ), 83752, 97274, (-8564520 : ℤ), (-8564520 : ℤ), (-46755210 : ℤ), (-149959411392 : ℤ), (-30647744 : ℤ), 2216113288, 13001593208616, 2553838776, 54439931719, 0, 0],
  ![(-200 : ℤ), 83752, (-62392 : ℤ), 32947038, (-8564520 : ℤ), (-57577080 : ℤ), (-27092484738 : ℤ), (-30647744 : ℤ), 6437558824, (-1362404217976 : ℤ), 2553838776, 23342064328, 77781996047, 0],
  ![(-200 : ℤ), 83752, (-62392 : ℤ), (-43612008 : ℤ), (-2100450 : ℤ), (-57577080 : ℤ), (-97708304760 : ℤ), 5141758, 6437558824, 8658516618280, (-1120699432 : ℤ), 23342064328, 23342064328, 1]]

private def d14_z : Fin 14 → ℤ :=
  ![87096283469752489718719279089937504350240392502067466987196059025969104656809994284465, 416726635134532799932628451968830313492473205879720513237716848368998735206099465, 1013850044720687004507953160552002051883518380431281481616171378944926224209017985, 5578789319239323831169596127219991104836797588261369141301947257667377180905, 66073973226767667769595524755341008237038152286777714367560419362619925572009, 65026998976792239527044832498906443101142120881616685455548438608385048541, 3375042039110276588024666387669968070515777248857005435046057536965, 32583726656884549521310390735633849391744165101139240349497643556247603445, 225038117715707545071497349192193096527539986543432269152121700059585, 49172203932865436995121806491226449695403951220945021892748369, 682696434818606506973662873867389181360190424549894498185644221382953, 56859129805561750354929152045631798735367079413724967604407815655153, 22732737246709074889311241559261422201095997766160091506241635886209, 125147968245659482609226898556259694697123886616355633753212731008104071653507097561486625]

private def S14_z : ℤ := 43461045451406492369640920265878814670769955858531666026610833453958583223748187147948035

private theorem Y14_diag : ∀ i : Fin 14, Y14_200 i i = 200 := by decide
private theorem Y14_nonadj : ∀ i j : Fin 14, i ≠ j → ¬ G14ᶜ.Adj i j → Y14_200 i j = 200 := by decide
private theorem d14_pos : ∀ k : Fin 14, 0 < d14_z k := by decide
private theorem L14_diag : ∀ i : Fin 14, L14_z i i ≠ 0 := by decide
private theorem L14_lower : ∀ i j : Fin 14, i < j → L14_z i j = 0 := by decide

private theorem D14_ldlt :
    ∀ i j : Fin 14, S14_z * ((if i = j then (699 : ℤ) else 0) - Y14_200 i j) =
      ∑ k : Fin 14, L14_z i k * d14_z k * L14_z j k := by
  decide

/-- Theorem 2(b): `ϑ(G₁₄ᶜ) < 699 / 200`. -/
theorem lovaszTheta_G14_compl_lt : lovaszTheta G14ᶜ < (699 : ℝ) / 200 := by
  let Y : Matrix (Fin 14) (Fin 14) ℝ := fun i j => (Y14_200 i j : ℝ) / 200
  have hSpos : (0 : ℝ) < (S14_z : ℝ) := by norm_num [S14_z]
  have hpd : (((699 : ℝ) / 200) • (1 : Matrix (Fin 14) (Fin 14) ℝ) - Y).PosDef := by
    refine posDef_of_lower_ldlt _
      (fun i k => (L14_z i k : ℝ))
      (fun k => (d14_z k : ℝ) / (200 * (S14_z : ℝ)))
      (fun k => div_pos (by exact_mod_cast d14_pos k) (by positivity))
      (fun i => by exact_mod_cast L14_diag i)
      (fun i j hij => by exact_mod_cast L14_lower i j hij) ?_
    intro i j
    have h := congrArg (fun z : ℤ => (z : ℝ)) (D14_ldlt i j)
    push_cast at h
    have hsum : (∑ k : Fin 14, (L14_z i k : ℝ) * ((d14_z k : ℝ) / (200 * (S14_z : ℝ))) * (L14_z j k : ℝ)) =
        (∑ k : Fin 14, (L14_z i k : ℝ) * (d14_z k : ℝ) * (L14_z j k : ℝ)) / (200 * (S14_z : ℝ)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum, ← h]
    by_cases hij : i = j
    · subst j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ite_true, smul_eq_mul, mul_one]
      dsimp [Y]
      field_simp
    · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, hij, ite_false, smul_eq_mul, mul_zero]
      dsimp [Y]
      field_simp
      ring
  refine lovaszTheta_lt_of_dual_posDef G14ᶜ Y ((699 : ℝ) / 200) (by norm_num)
    (fun i => by simp [Y, Y14_diag i])
    (fun i j hne hna => by simp [Y, Y14_nonadj i j hne hna]) hpd

/-- Theorem 2 (`thm:G14`): 14-vertex superadditive pair certifying `s* ≤ 28`, `n₀ ≤ 14`,
`ϑ(G₁₄) > 2800/699 > 4`, and `max(Θ(G₁₄), Θ(G₁₄ᶜ)) = 4`. -/
theorem theorem_G14 :
    indepNumber G14 = 4 ∧
    shannonCapacity G14 = 4 ∧
    haemersMinrank (ZMod 3) G14 = 4 ∧
    shannonCapacity G14ᶜ ≤ lovaszTheta G14ᶜ ∧
    lovaszTheta G14ᶜ < (699 : ℝ) / 200 ∧
    shannonCapacity G14 * shannonCapacity G14ᶜ < (699 : ℝ) / 50 ∧
    (699 : ℝ) / 50 < 14 ∧
    (14 : ℝ) ≤ indepNumber (strongProd G14 G14ᶜ) ∧
    (15 : ℝ) / 2 ≤ shannonCapacity (disjointUnionGraph G14 G14ᶜ) ∧
    shannonCapacity G14 + shannonCapacity G14ᶜ < (1499 : ℝ) / 200 ∧
    (2800 : ℝ) / 699 < lovaszTheta G14 ∧
    max (shannonCapacity G14) (shannonCapacity G14ᶜ) = 4 := by
  obtain ⟨hα, hΘ, hmr⟩ := G14_alpha_capacity_minrank
  have hΘc_le_θ : shannonCapacity G14ᶜ ≤ lovaszTheta G14ᶜ := shannonCapacity_le_lovaszTheta G14ᶜ
  have hθc_lt : lovaszTheta G14ᶜ < (699 : ℝ) / 200 := lovaszTheta_G14_compl_lt
  have hΘc_lt : shannonCapacity G14ᶜ < (699 : ℝ) / 200 := lt_of_le_of_lt hΘc_le_θ hθc_lt
  have hdiag : (14 : ℝ) ≤ indepNumber (strongProd G14 G14ᶜ) := by
    have hd : 14 ≤ indepNumber (strongProd G14 G14ᶜ) := by
      simpa only [compl_compl, Fintype.card_fin] using diagonal_product_indep_ge G14ᶜ
    exact_mod_cast hd
  have hunion : (15 : ℝ) / 2 ≤ shannonCapacity (disjointUnionGraph G14 G14ᶜ) := by
    have h := unbalanced_binomial_lower_of_indep G14 G14ᶜ (a := 4) (P := 14)
      (by norm_num) (by simp [hα]) (by norm_num) hdiag (by norm_num)
    linarith
  have hθ14_gt : (2800 : ℝ) / 699 < lovaszTheta G14 := by
    have hprod := lovaszTheta_mul_compl_ge_card G14
    simp only [Fintype.card_fin, Nat.cast_ofNat] at hprod
    have hθc_pos : 0 < lovaszTheta G14ᶜ :=
      lt_of_lt_of_le (by exact_mod_cast one_le_indepNumber G14ᶜ) (indepNumber_le_lovaszTheta G14ᶜ)
    have hθ_pos : 0 < lovaszTheta G14 :=
      lt_of_lt_of_le (by exact_mod_cast one_le_indepNumber G14) (indepNumber_le_lovaszTheta G14)
    nlinarith
  have hmax : max (shannonCapacity G14) (shannonCapacity G14ᶜ) = 4 := by
    rw [hΘ, max_eq_left]
    linarith
  refine ⟨hα, hΘ, hmr, hΘc_le_θ, hθc_lt, ?_, by norm_num, hdiag, hunion, ?_, hθ14_gt, hmax⟩
  · rw [hΘ]; linarith
  · rw [hΘ]; linarith

end InfoTheory.PaperProofs.ShannonCapacitySuperadditivitySmallest
