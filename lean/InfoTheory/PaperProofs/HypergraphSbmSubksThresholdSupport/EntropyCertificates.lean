import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.EntropyExpansion

/-! Exact certificates for the entropy gap at five to ten colors. The scaled moments of the
lognormal sums are integers; each row is computed from the previous one by the kernel. -/

open Finset BigOperators

namespace InfoTheory.PaperProofs.HypergraphSbmSubksThreshold

/-- One convolution step for the scaled moments with `r = a / b`. -/
def nextEntry (a b : ℕ) (L : List ℕ) (k : ℕ) : ℕ :=
  ((List.range (k + 1)).map fun i =>
    a ^ i.choose 2 * b ^ (i * (k - i)) * L.getD (k - i) 0 * k.choose i).sum

/-- `L'` lists the first eight entries of the step applied to `L`. -/
def checkRow (a b : ℕ) (L L' : List ℕ) : Bool :=
  (List.range 8).all fun k => L'.getD k 0 == nextEntry a b L k

/-- The list `L` holds the scaled moments of order at most seven for `m` summands. -/
def RowCorrect (a b m : ℕ) (L : List ℕ) : Prop :=
  ∀ k < 8, sumMoment ((a : ℚ) / b) m k = (L.getD k 0 : ℕ) / (b : ℚ) ^ k.choose 2

theorem choose_two_split {i k : ℕ} (h : i ≤ k) :
    k.choose 2 = i.choose 2 + (k - i).choose 2 + i * (k - i) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  have : (((i + j).choose 2 : ℕ) : ℚ) = ((i.choose 2 + j.choose 2 + i * j : ℕ) : ℚ) := by
    push_cast [Nat.cast_choose_two]; ring
  exact_mod_cast this

theorem rowCorrect_zero (a b : ℕ) : RowCorrect a b 0 [1] := by
  intro k _
  cases k <;> simp [sumMoment]

theorem RowCorrect.step {a b m : ℕ} (hb : 0 < b) {L L' : List ℕ} (h : RowCorrect a b m L)
    (hc : checkRow a b L L' = true) : RowCorrect a b (m + 1) L' := by
  intro k hk
  have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have h1 : L'.getD k 0 = nextEntry a b L k := by
    have := List.all_eq_true.mp hc k (List.mem_range.mpr hk)
    exact beq_iff_eq.mp this
  have h2 : nextEntry a b L k = ∑ i ∈ range (k + 1),
      a ^ i.choose 2 * b ^ (i * (k - i)) * L.getD (k - i) 0 * k.choose i := rfl
  rw [h1, h2, sumMoment, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [h (k - i) (by omega), choose_two_split hik, pow_add, pow_add, div_pow]
  push_cast
  field_simp

private theorem row_5 : RowCorrect 23 20 5
    [1, 5, 515, 1092835, 47781459445, 43050087580068245, 799386338681123172228035, 305965585326886090983674967948115] :=
  have h0 := rowCorrect_zero 23 20
  have h1 := h0.step (by norm_num) (L' := [1, 1, 23, 12167, 148035889, 41426511213649, 266635235464391245607, 39471584120695485887249589623])
    (by decide +kernel)
  have h2 := h1.step (by norm_num) (L' := [1, 2, 86, 79534, 1582599778, 677906924827298, 6254841948188904091214, 1244059250995778611998371179246])
    (by decide +kernel)
  have h3 := h2.step (by norm_num) (L' := [1, 3, 189, 250101, 6953291667, 4062682840840947, 49903474031293538536821, 12891968931039283093533364768869])
    (by decide +kernel)
  have h4 := h3.step (by norm_num) (L' := [1, 4, 332, 571868, 20445711556, 15175235859254596, 233875215137898294582428, 74860044458864922645692230358492])
    (by decide +kernel)
  have h5 := h4.step (by norm_num) (L' := [1, 5, 515, 1092835, 47781459445, 43050087580068245, 799386338681123172228035, 305965585326886090983674967948115])
    (by decide +kernel)
  h5

private theorem certificate_5 : (13976196 / 100000000 : ℚ) / (2 * (5 : ℕ)) + (((5 : ℕ) : ℚ) - 1) *
    (13976196 / 100000000) ^ 2 / (4 * ((5 : ℕ) : ℚ) ^ 2) < expansionValue (23 / 20 : ℚ) 5 := by
  have e0 : sumMoment (23 / 20 : ℚ) 5 0 = 1 := by
    have h := row_5 0 (by norm_num)
    norm_num [Nat.choose] at h ⊢
    exact h
  have e1 : sumMoment (23 / 20 : ℚ) 5 1 = 5 := by
    have h := row_5 1 (by norm_num)
    norm_num [Nat.choose] at h ⊢
    exact h
  have e2 : sumMoment (23 / 20 : ℚ) 5 2 = 103 / 4 := by
    have h := row_5 2 (by norm_num)
    norm_num [Nat.choose] at h ⊢
    exact h
  have e3 : sumMoment (23 / 20 : ℚ) 5 3 = 218567 / 1600 := by
    have h := row_5 3 (by norm_num)
    norm_num [Nat.choose] at h ⊢
    exact h
  have e4 : sumMoment (23 / 20 : ℚ) 5 4 = 9556291889 / 12800000 := by
    have h := row_5 4 (by norm_num)
    norm_num [Nat.choose] at h ⊢
    exact h
  have e5 : sumMoment (23 / 20 : ℚ) 5 5 = 8610017516013649 / 2048000000000 := by
    have h := row_5 5 (by norm_num)
    norm_num [Nat.choose] at h ⊢
    exact h
  have e6 : sumMoment (23 / 20 : ℚ) 5 6 = 159877267736224634445607 / 6553600000000000000 := by
    have h := row_5 6 (by norm_num)
    norm_num [Nat.choose] at h ⊢
    exact h
  have e7 : sumMoment (23 / 20 : ℚ) 5 7 = 61193117065377218196734993589623 / 419430400000000000000000000 := by
    have h := row_5 7 (by norm_num)
    norm_num [Nat.choose] at h ⊢
    exact h
  simp only [expansionValue, Finset.sum_range_succ, Finset.sum_range_zero, e0, e1, e2, e3, e4, e5, e6, e7]
  norm_num [Nat.choose]

private theorem row_6 : RowCorrect 49 40 6
    [1, 6, 1494, 15441894, 6627014443206, 118123627223769672006, 87480806799928843230959179494, 2692952496843069826135398053390771856294] :=
  have h0 := rowCorrect_zero 49 40
  have h1 := h0.step (by norm_num) (L' := [1, 1, 49, 117649, 13841287201, 79792266297612001, 22539340290692258087863249, 311973482284542371301330321821976049])
    (by decide +kernel)
  have h2 := h1.step (by norm_num) (L' := [1, 2, 178, 705698, 124798222402, 986173982860824002, 349039707154965215004526498, 5550752857714555413608624874299952098])
    (by decide +kernel)
  have h3 := h2.step (by norm_num) (L' := [1, 3, 387, 2148147, 513504405603, 5291849303289636003, 2354157881707227830749989747, 45288268039830879753926914057433928147])
    (by decide +kernel)
  have h4 := h3.step (by norm_num) (L' := [1, 4, 676, 4828996, 1458897436804, 18652335821184048004, 10100172064561409065324252996, 231869560358128210319421228271223904196])
    (by decide +kernel)
  have h5 := h4.step (by norm_num) (L' := [1, 5, 1045, 9132245, 3338218916005, 51064255770144060005, 32704582597750957878727316245, 877526562651953029137416597915669880245])
    (by decide +kernel)
  have h6 := h5.step (by norm_num) (L' := [1, 6, 1494, 15441894, 6627014443206, 118123627223769672006, 87480806799928843230959179494, 2692952496843069826135398053390771856294])
    (by decide +kernel)
  h6

private theorem certificate_6 : (20294086 / 100000000 : ℚ) / (2 * (6 : ℕ)) + (((6 : ℕ) : ℚ) - 1) *
    (20294086 / 100000000) ^ 2 / (4 * ((6 : ℕ) : ℚ) ^ 2) < expansionValue (49 / 40 : ℚ) 6 := by
  have e0 : sumMoment (49 / 40 : ℚ) 6 0 = 1 := by
    have h := row_6 0 (by norm_num)
    norm_num [Nat.choose] at h ⊢
    exact h
  have e1 : sumMoment (49 / 40 : ℚ) 6 1 = 6 := by
    have h := row_6 1 (by norm_num)
    norm_num [Nat.choose] at h ⊢
    exact h
  have e2 : sumMoment (49 / 40 : ℚ) 6 2 = 747 / 20 := by
    have h := row_6 2 (by norm_num)
    norm_num [Nat.choose] at h ⊢
    exact h
  have e3 : sumMoment (49 / 40 : ℚ) 6 3 = 7720947 / 32000 := by
    have h := row_6 3 (by norm_num)
    norm_num [Nat.choose] at h ⊢
    exact h
  have e4 : sumMoment (49 / 40 : ℚ) 6 4 = 3313507221603 / 2048000000 := by
    have h := row_6 4 (by norm_num)
    norm_num [Nat.choose] at h ⊢
    exact h
  have e5 : sumMoment (49 / 40 : ℚ) 6 5 = 59061813611884836003 / 5242880000000000 := by
    have h := row_6 5 (by norm_num)
    norm_num [Nat.choose] at h ⊢
    exact h
  have e6 : sumMoment (49 / 40 : ℚ) 6 6 = 43740403399964421615479589747 / 536870912000000000000000 := by
    have h := row_6 6 (by norm_num)
    norm_num [Nat.choose] at h ⊢
    exact h
  have e7 : sumMoment (49 / 40 : ℚ) 6 7 = 1346476248421534913067699026695385928147 / 2199023255552000000000000000000000 := by
    have h := row_6 7 (by norm_num)
    norm_num [Nat.choose] at h ⊢
    exact h
  simp only [expansionValue, Finset.sum_range_succ, Finset.sum_range_zero, e0, e1, e2, e3, e4, e5, e6, e7]
  norm_num [Nat.choose]

private theorem row_7 : RowCorrect 53 40 7
    [1, 7, 2051, 25166939, 12940859071903, 279056311797428991343, 252593698310810418600906617099, 9608837570658466277791139089390189544771] :=
  have h0 := rowCorrect_zero 53 40
  have h1 := h0.step (by norm_num) (L' := [1, 1, 53, 148877, 22164361129, 174887470365513049, 73137151889028619724488157, 1621038246414954860589967996431649253])
    (by decide +kernel)
  have h2 := h1.step (by norm_num) (L' := [1, 2, 186, 806554, 163699986258, 1563570789153426098, 708338720820284090060176314, 15393413807600879486708611107871298506])
    (by decide +kernel)
  have h3 := h2.step (by norm_num) (L' := [1, 3, 399, 2357031, 619986075387, 7286386033163739147, 3844747071842762251007064471, 91736822836260613479170418934318947759])
    (by decide +kernel)
  have h4 := h3.step (by norm_num) (L' := [1, 4, 692, 5184308, 1684705828516, 23798140959196452196, 14656315560433618942565152628, 395164389034870901703429881075774597012])
    (by decide +kernel)
  have h5 := h4.step (by norm_num) (L' := [1, 5, 1065, 9672385, 3749846445645, 62146406204051565245, 44112682782738170004734440785, 1344540448831707072689581487132238246265])
    (by decide +kernel)
  have h6 := h5.step (by norm_num) (L' := [1, 6, 1518, 16205262, 7305699126774, 139229806484529078294, 112313140939089891277514928942, 3841448800360325253032359726703709895518])
    (by decide +kernel)
  have h7 := h6.step (by norm_num) (L' := [1, 7, 2051, 25166939, 12940859071903, 279056311797428991343, 252593698310810418600906617099, 9608837570658466277791139089390189544771])
    (by decide +kernel)
  h7

private theorem certificate_7 : (28141247 / 100000000 : ℚ) / (2 * (7 : ℕ)) + (((7 : ℕ) : ℚ) - 1) *
    (28141247 / 100000000) ^ 2 / (4 * ((7 : ℕ) : ℚ) ^ 2) < expansionValue (53 / 40 : ℚ) 7 := by
  have e0 : sumMoment (53 / 40 : ℚ) 7 0 = 1 := by
    have h := row_7 0 (by norm_num)
    norm_num [Nat.choose] at h ⊢
    exact h
  have e1 : sumMoment (53 / 40 : ℚ) 7 1 = 7 := by
    have h := row_7 1 (by norm_num)
    norm_num [Nat.choose] at h ⊢
    exact h
  have e2 : sumMoment (53 / 40 : ℚ) 7 2 = 2051 / 40 := by
    have h := row_7 2 (by norm_num)
    norm_num [Nat.choose] at h ⊢
    exact h
  have e3 : sumMoment (53 / 40 : ℚ) 7 3 = 25166939 / 64000 := by
    have h := row_7 3 (by norm_num)
    norm_num [Nat.choose] at h ⊢
    exact h
  have e4 : sumMoment (53 / 40 : ℚ) 7 4 = 12940859071903 / 4096000000 := by
    have h := row_7 4 (by norm_num)
    norm_num [Nat.choose] at h ⊢
    exact h
  have e5 : sumMoment (53 / 40 : ℚ) 7 5 = 279056311797428991343 / 10485760000000000 := by
    have h := row_7 5 (by norm_num)
    norm_num [Nat.choose] at h ⊢
    exact h
  have e6 : sumMoment (53 / 40 : ℚ) 7 6 = 252593698310810418600906617099 / 1073741824000000000000000 := by
    have h := row_7 6 (by norm_num)
    norm_num [Nat.choose] at h ⊢
    exact h
  have e7 : sumMoment (53 / 40 : ℚ) 7 7 = 9608837570658466277791139089390189544771 / 4398046511104000000000000000000000 := by
    have h := row_7 7 (by norm_num)
    norm_num [Nat.choose] at h ⊢
    exact h
  simp only [expansionValue, Finset.sum_range_succ, Finset.sum_range_zero, e0, e1, e2, e3, e4, e5, e6, e7]
  norm_num [Nat.choose]

private theorem row_8 : RowCorrect 11 8 8
    [1, 8, 536, 300952, 1417150792, 56017773332168, 18609635647364701976, 52038035121789987987667672] :=
  have h0 := rowCorrect_zero 11 8
  have h1 := h0.step (by norm_num) (L' := [1, 1, 11, 1331, 1771561, 25937424601, 4177248169415651, 7400249944258160101211])
    (by decide +kernel)
  have h2 := h1.step (by norm_num) (L' := [1, 2, 38, 6886, 11968594, 201198993842, 33117218852284358, 54340397802623407230646])
    (by decide +kernel)
  have h3 := h2.step (by norm_num) (L' := [1, 3, 81, 19737, 43567227, 875967148683, 161727042135948201, 277625977614010955077137])
    (by decide +kernel)
  have h4 := h3.step (by norm_num) (L' := [1, 4, 140, 42956, 115835044, 2754759132004, 580659437163728780, 1093004986727408115653996])
    (by decide +kernel)
  have h5 := h4.step (by norm_num) (L' := [1, 5, 215, 79615, 254331085, 7025276007485, 1683394033054786415, 3515589992090030348707015])
    (by decide +kernel)
  have h6 := h5.step (by norm_num) (L' := [1, 6, 306, 132786, 490905846, 15487251678486, 4178651437727938386, 9672034141181688100170786])
    (by decide +kernel)
  have h7 := h6.step (by norm_num) (L' := [1, 7, 413, 205541, 863701279, 30681301906927, 9228140054629436213, 23550946872661112499745661])
    (by decide +kernel)
  have h8 := h7.step (by norm_num) (L' := [1, 8, 536, 300952, 1417150792, 56017773332168, 18609635647364701976, 52038035121789987987667672])
    (by decide +kernel)
  h8

private theorem certificate_8 : (31845375 / 100000000 : ℚ) / (2 * (8 : ℕ)) + (((8 : ℕ) : ℚ) - 1) *
    (31845375 / 100000000) ^ 2 / (4 * ((8 : ℕ) : ℚ) ^ 2) < expansionValue (11 / 8 : ℚ) 8 := by
  have e0 : sumMoment (11 / 8 : ℚ) 8 0 = 1 := by
    have h := row_8 0 (by norm_num)
    norm_num [Nat.choose] at h ⊢
    exact h
  have e1 : sumMoment (11 / 8 : ℚ) 8 1 = 8 := by
    have h := row_8 1 (by norm_num)
    norm_num [Nat.choose] at h ⊢
    exact h
  have e2 : sumMoment (11 / 8 : ℚ) 8 2 = 67 := by
    have h := row_8 2 (by norm_num)
    norm_num [Nat.choose] at h ⊢
    exact h
  have e3 : sumMoment (11 / 8 : ℚ) 8 3 = 37619 / 64 := by
    have h := row_8 3 (by norm_num)
    norm_num [Nat.choose] at h ⊢
    exact h
  have e4 : sumMoment (11 / 8 : ℚ) 8 4 = 177143849 / 32768 := by
    have h := row_8 4 (by norm_num)
    norm_num [Nat.choose] at h ⊢
    exact h
  have e5 : sumMoment (11 / 8 : ℚ) 8 5 = 7002221666521 / 134217728 := by
    have h := row_8 5 (by norm_num)
    norm_num [Nat.choose] at h ⊢
    exact h
  have e6 : sumMoment (11 / 8 : ℚ) 8 6 = 2326204455920587747 / 4398046511104 := by
    have h := row_8 6 (by norm_num)
    norm_num [Nat.choose] at h ⊢
    exact h
  have e7 : sumMoment (11 / 8 : ℚ) 8 7 = 6504754390223748498458459 / 1152921504606846976 := by
    have h := row_8 7 (by norm_num)
    norm_num [Nat.choose] at h ⊢
    exact h
  simp only [expansionValue, Finset.sum_range_succ, Finset.sum_range_zero, e0, e1, e2, e3, e4, e5, e6, e7]
  norm_num [Nat.choose]

private theorem row_9 : RowCorrect 29 20 9
    [1, 9, 1701, 6757101, 564773825889, 994574109669301809, 36968243795420373522368541, 29076062646070853857342593257144661] :=
  have h0 := rowCorrect_zero 29 20
  have h1 := h0.step (by norm_num) (L' := [1, 1, 29, 24389, 594823321, 420707233300201, 8629188747598184440949, 5132842708382182842735812571629])
    (by decide +kernel)
  have h2 := h1.step (by norm_num) (L' := [1, 2, 98, 118378, 3557902642, 2698451460200402, 52752431066276087281898, 27404122668848261560881929143258])
    (by decide +kernel)
  have h3 := h2.step (by norm_num) (L' := [1, 3, 207, 329967, 12230037963, 10643971880700603, 220916360115713708522847, 112130159430507550919238349714887])
    (by decide +kernel)
  have h4 := h3.step (by norm_num) (L' := [1, 4, 356, 707156, 31488029284, 31631527694800804, 724024631775591048163796, 383834486029040885682605074286516])
    (by decide +kernel)
  have h5 := h4.step (by norm_num) (L' := [1, 5, 545, 1297945, 67744676605, 77827698102501005, 1980862404645588106204745, 1128656957261900620615782102858145])
    (by decide +kernel)
  have h6 := h5.step (by norm_num) (L' := [1, 6, 774, 2150334, 128948779926, 167420182303801206, 4727213780045384882645694, 2922740818411510630483569435429774])
    (by decide +kernel)
  have h7 := h6.step (by norm_num) (L' := [1, 7, 1043, 3312323, 224585139247, 325846599498701407, 10148572202014661377486643, 6817167380496466310050767072001403])
    (by decide +kernel)
  have h8 := h7.step (by norm_num) (L' := [1, 8, 1352, 4831912, 365674554568, 587023288887201608, 20036443817313097590727592, 14590007948130734574082175012573032])
    (by decide +kernel)
  have h9 := h8.step (by norm_num) (L' := [1, 9, 1701, 6757101, 564773825889, 994574109669301809, 36968243795420373522368541, 29076062646070853857342593257144661])
    (by decide +kernel)
  h9

private theorem certificate_9 : (37156357 / 100000000 : ℚ) / (2 * (9 : ℕ)) + (((9 : ℕ) : ℚ) - 1) *
    (37156357 / 100000000) ^ 2 / (4 * ((9 : ℕ) : ℚ) ^ 2) < expansionValue (29 / 20 : ℚ) 9 := by
  have e0 : sumMoment (29 / 20 : ℚ) 9 0 = 1 := by
    have h := row_9 0 (by norm_num)
    norm_num [Nat.choose] at h ⊢
    exact h
  have e1 : sumMoment (29 / 20 : ℚ) 9 1 = 9 := by
    have h := row_9 1 (by norm_num)
    norm_num [Nat.choose] at h ⊢
    exact h
  have e2 : sumMoment (29 / 20 : ℚ) 9 2 = 1701 / 20 := by
    have h := row_9 2 (by norm_num)
    norm_num [Nat.choose] at h ⊢
    exact h
  have e3 : sumMoment (29 / 20 : ℚ) 9 3 = 6757101 / 8000 := by
    have h := row_9 3 (by norm_num)
    norm_num [Nat.choose] at h ⊢
    exact h
  have e4 : sumMoment (29 / 20 : ℚ) 9 4 = 564773825889 / 64000000 := by
    have h := row_9 4 (by norm_num)
    norm_num [Nat.choose] at h ⊢
    exact h
  have e5 : sumMoment (29 / 20 : ℚ) 9 5 = 994574109669301809 / 10240000000000 := by
    have h := row_9 5 (by norm_num)
    norm_num [Nat.choose] at h ⊢
    exact h
  have e6 : sumMoment (29 / 20 : ℚ) 9 6 = 36968243795420373522368541 / 32768000000000000000 := by
    have h := row_9 6 (by norm_num)
    norm_num [Nat.choose] at h ⊢
    exact h
  have e7 : sumMoment (29 / 20 : ℚ) 9 7 = 29076062646070853857342593257144661 / 2097152000000000000000000000 := by
    have h := row_9 7 (by norm_num)
    norm_num [Nat.choose] at h ⊢
    exact h
  simp only [expansionValue, Finset.sum_range_succ, Finset.sum_range_zero, e0, e1, e2, e3, e4, e5, e6, e7]
  norm_num [Nat.choose]

private theorem row_10 : RowCorrect 3 2 10
    [1, 10, 210, 9270, 861210, 168651450, 69766492590, 61151908956030] :=
  have h0 := rowCorrect_zero 3 2
  have h1 := h0.step (by norm_num) (L' := [1, 1, 3, 27, 729, 59049, 14348907, 10460353203])
    (by decide +kernel)
  have h2 := h1.step (by norm_num) (L' := [1, 2, 10, 126, 4050, 338418, 75633750, 47039575014])
    (by decide +kernel)
  have h3 := h2.step (by norm_num) (L' := [1, 3, 21, 345, 13419, 1252827, 287119809, 167614993305])
    (by decide +kernel)
  have h4 := h3.step (by norm_num) (L' := [1, 4, 36, 732, 33828, 3585636, 884782764, 521474859468])
    (by decide +kernel)
  have h5 := h4.step (by norm_num) (L' := [1, 5, 55, 1335, 71805, 8611725, 2325782295, 1438499737215])
    (by decide +kernel)
  have h6 := h5.step (by norm_num) (L' := [1, 6, 78, 2202, 135414, 18220374, 5400528642, 3565907298738])
    (by decide +kernel)
  have h7 := h6.step (by norm_num) (L' := [1, 7, 105, 3381, 234255, 35038143, 11368342125, 8063130174309])
    (by decide +kernel)
  have h8 := h7.step (by norm_num) (L' := [1, 8, 136, 4920, 379464, 62551752, 22116705624, 16865396501400])
    (by decide +kernel)
  have h9 := h8.step (by norm_num) (L' := [1, 9, 171, 6867, 583713, 105230961, 40344110019, 33026582819403])
    (by decide +kernel)
  have h10 := h9.step (by norm_num) (L' := [1, 10, 210, 9270, 861210, 168651450, 69766492590, 61151908956030])
    (by decide +kernel)
  h10

private theorem certificate_10 : (40546512 / 100000000 : ℚ) / (2 * (10 : ℕ)) + (((10 : ℕ) : ℚ) - 1) *
    (40546512 / 100000000) ^ 2 / (4 * ((10 : ℕ) : ℚ) ^ 2) < expansionValue (3 / 2 : ℚ) 10 := by
  have e0 : sumMoment (3 / 2 : ℚ) 10 0 = 1 := by
    have h := row_10 0 (by norm_num)
    norm_num [Nat.choose] at h ⊢
    exact h
  have e1 : sumMoment (3 / 2 : ℚ) 10 1 = 10 := by
    have h := row_10 1 (by norm_num)
    norm_num [Nat.choose] at h ⊢
    exact h
  have e2 : sumMoment (3 / 2 : ℚ) 10 2 = 105 := by
    have h := row_10 2 (by norm_num)
    norm_num [Nat.choose] at h ⊢
    exact h
  have e3 : sumMoment (3 / 2 : ℚ) 10 3 = 4635 / 4 := by
    have h := row_10 3 (by norm_num)
    norm_num [Nat.choose] at h ⊢
    exact h
  have e4 : sumMoment (3 / 2 : ℚ) 10 4 = 430605 / 32 := by
    have h := row_10 4 (by norm_num)
    norm_num [Nat.choose] at h ⊢
    exact h
  have e5 : sumMoment (3 / 2 : ℚ) 10 5 = 84325725 / 512 := by
    have h := row_10 5 (by norm_num)
    norm_num [Nat.choose] at h ⊢
    exact h
  have e6 : sumMoment (3 / 2 : ℚ) 10 6 = 34883246295 / 16384 := by
    have h := row_10 6 (by norm_num)
    norm_num [Nat.choose] at h ⊢
    exact h
  have e7 : sumMoment (3 / 2 : ℚ) 10 7 = 30575954478015 / 1048576 := by
    have h := row_10 7 (by norm_num)
    norm_num [Nat.choose] at h ⊢
    exact h
  simp only [expansionValue, Finset.sum_range_succ, Finset.sum_range_zero, e0, e1, e2, e3, e4, e5, e6, e7]
  norm_num [Nat.choose]

/-- For five to ten colors the information of the Gaussian channel falls below the quadratic
that corresponds to the Kesten--Stigum threshold. The certificates are exact rational
computations checked by the kernel. -/
theorem gaussian_gap {q : ℕ} (h5 : 5 ≤ q) (h10 : q ≤ 10) :
    ∃ t : ℝ, 0 < t ∧
      Real.log q - gaussianEntropy q (q * t) < (q - 1) * t / 2 - (q - 1) * t ^ 2 / 4 := by
  have h : q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 ∨ q = 10 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact gaussian_gap_of_certificate (r := 23 / 20) (u := 13976196 / 100000000) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) certificate_5
  · exact gaussian_gap_of_certificate (r := 49 / 40) (u := 20294086 / 100000000) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) certificate_6
  · exact gaussian_gap_of_certificate (r := 53 / 40) (u := 28141247 / 100000000) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) certificate_7
  · exact gaussian_gap_of_certificate (r := 11 / 8) (u := 31845375 / 100000000) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) certificate_8
  · exact gaussian_gap_of_certificate (r := 29 / 20) (u := 37156357 / 100000000) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) certificate_9
  · exact gaussian_gap_of_certificate (r := 3 / 2) (u := 40546512 / 100000000) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) certificate_10

end InfoTheory.PaperProofs.HypergraphSbmSubksThreshold
