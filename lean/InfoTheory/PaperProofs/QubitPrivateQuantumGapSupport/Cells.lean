import InfoTheory.PaperProofs.QubitPrivateQuantumGapSupport.ScalarTest
import InfoTheory.PaperProofs.IntervalCertSupport

/-! Eight rational cells that finish the scalar inequality away from `m = 2`. -/

namespace InfoTheory.PaperProofs.QubitPrivateQuantumGap
open Real InfoTheory.PaperProofs.IntervalCert

theorem log_encl (x lo hi : ℚ)
    (h : 0 < x ∧ (ExpOK lo 28 10 ∧ expHi lo 28 10 ≤ x) ∧
      (ExpOK hi 28 10 ∧ x ≤ expLo hi 28 10)) : (lo : ℝ) ≤ log (x : ℝ) ∧ log (x : ℝ) ≤ (hi : ℝ) :=
  encl_log 28 10 lo hi (encl_const x rfl) h

theorem log_two_encl : (0.69314718 : ℝ) ≤ log 2 ∧ log 2 ≤ (0.693147181 : ℝ) := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  constructor <;> linarith

theorem cell_0 {q : Tail} {t : ℝ} (hm : q.m = mt t) (hH : q.H ≤ Bt t)
    (hl : (17/100 : ℝ) ≤ t) (hr : t ≤ (47/200 : ℝ)) : Good (2212/10000) q := by
  have l2 := log_two_encl
  have hx : ((-9794977/5000000 : ℚ) : ℝ) ≤ log ((141/1000 : ℚ) : ℝ) ∧ log ((141/1000 : ℚ) : ℝ) ≤ ((-195899537/100000000 : ℚ) : ℝ) :=
    log_encl _ _ _ (by decide +kernel)
  have hx' : ((-15198637/100000000 : ℚ) : ℝ) ≤ log ((859/1000 : ℚ) : ℝ) ∧ log ((859/1000 : ℚ) : ℝ) ≤ ((-7599317/50000000 : ℚ) : ℝ) :=
    log_encl _ _ _ (by decide +kernel)
  have hu : ((-153525853/100000000 : ℚ) : ℝ) ≤ log ((1077/5000 : ℚ) : ℝ) ∧ log ((1077/5000 : ℚ) : ℝ) ≤ ((-3070517/2000000 : ℚ) : ℝ) :=
    log_encl _ _ _ (by decide +kernel)
  have hu' : ((-12129063/50000000 : ℚ) : ℝ) ≤ log ((3923/5000 : ℚ) : ℝ) ∧ log ((3923/5000 : ℚ) : ℝ) ≤ ((-24258123/100000000 : ℚ) : ℝ) :=
    log_encl _ _ _ (by decide +kernel)
  have hw : ((18009633/25000000 : ℚ) : ℝ) ≤ log ((82209/40000 : ℚ) : ℝ) ∧ log ((82209/40000 : ℚ) : ℝ) ≤ ((14407707/20000000 : ℚ) : ℝ) :=
    log_encl _ _ _ (by decide +kernel)
  have ht : ((-72408489/50000000 : ℚ) : ℝ) ≤ log ((47/200 : ℚ) : ℝ) ∧ log ((47/200 : ℚ) : ℝ) ≤ ((-5792679/4000000 : ℚ) : ℝ) :=
    log_encl _ _ _ (by decide +kernel)
  push_cast at hx hx' hu hu' hw ht
  have hB : Bn (47/200) = log (82209/40000) - 4418/82209 * log (47/200) := by
    unfold Bn
    congr 2 <;> norm_num
  have eu : (1 : ℝ) - 1077/5000 = 3923/5000 := by norm_num
  have ex : (1 : ℝ) - 141/1000 = 859/1000 := by norm_num
  refine cell (tl := 17/100) (tr := 47/200) (D := 20289/67378) (x := 141/1000) (u := 1077/5000)
    (L := 3577/2000) hm hH (by norm_num) hl hr (by norm_num) (by unfold mt; norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_
  · rw [hB]; linarith
  · rw [hB, eu]; linarith
  · rw [hB, eu]; linarith
  · rw [ex]; linarith
  · linarith

theorem cell_1 {q : Tail} {t : ℝ} (hm : q.m = mt t) (hH : q.H ≤ Bt t)
    (hl : (47/200 : ℝ) ≤ t) (hr : t ≤ (61/200 : ℝ)) : Good (2212/10000) q := by
  have l2 := log_two_encl
  have hx : ((-204794289/100000000 : ℚ) : ℝ) ≤ log ((129/1000 : ℚ) : ℝ) ∧ log ((129/1000 : ℚ) : ℝ) ≤ ((-102397143/50000000 : ℚ) : ℝ) :=
    log_encl _ _ _ (by decide +kernel)
  have hx' : ((-3452833/25000000 : ℚ) : ℝ) ≤ log ((871/1000 : ℚ) : ℝ) ∧ log ((871/1000 : ℚ) : ℝ) ≤ ((-13811329/100000000 : ℚ) : ℝ) :=
    log_encl _ _ _ (by decide +kernel)
  have hu : ((-38922323/25000000 : ℚ) : ℝ) ≤ log ((21079/100000 : ℚ) : ℝ) ∧ log ((21079/100000 : ℚ) : ℝ) ≤ ((-155689289/100000000 : ℚ) : ℝ) :=
    log_encl _ _ _ (by decide +kernel)
  have hu' : ((-4734457/20000000 : ℚ) : ℝ) ≤ log ((78921/100000 : ℚ) : ℝ) ∧ log ((78921/100000 : ℚ) : ℝ) ≤ ((-11836141/50000000 : ℚ) : ℝ) :=
    log_encl _ _ _ (by decide +kernel)
  have hw : ((73861037/100000000 : ℚ) : ℝ) ≤ log ((83721/40000 : ℚ) : ℝ) ∧ log ((83721/40000 : ℚ) : ℝ) ≤ ((923263/1250000 : ℚ) : ℝ) :=
    log_encl _ _ _ (by decide +kernel)
  have ht : ((-3710761/3125000 : ℚ) : ℝ) ≤ log ((61/200 : ℚ) : ℝ) ∧ log ((61/200 : ℚ) : ℝ) ≤ ((-118744349/100000000 : ℚ) : ℝ) :=
    log_encl _ _ _ (by decide +kernel)
  push_cast at hx hx' hu hu' hw ht
  have hB : Bn (61/200) = log (83721/40000) - 7442/83721 * log (61/200) := by
    unfold Bn
    congr 2 <;> norm_num
  have eu : (1 : ℝ) - 21079/100000 = 78921/100000 := by norm_num
  have ex : (1 : ℝ) - 129/1000 = 871/1000 := by norm_num
  refine cell (tl := 47/200) (tr := 61/200) (D := 27403/94006) (x := 129/1000) (u := 21079/100000)
    (L := 3799/2000) hm hH (by norm_num) hl hr (by norm_num) (by unfold mt; norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_
  · rw [hB]; linarith
  · rw [hB, eu]; linarith
  · rw [hB, eu]; linarith
  · rw [ex]; linarith
  · linarith

theorem cell_2 {q : Tail} {t : ℝ} (hm : q.m = mt t) (hH : q.H ≤ Bt t)
    (hl : (61/200 : ℝ) ≤ t) (hr : t ≤ (19/50 : ℝ)) : Good (2212/10000) q := by
  have l2 := log_two_encl
  have hx : ((-26819767/12500000 : ℚ) : ℝ) ≤ log ((117/1000 : ℚ) : ℝ) ∧ log ((117/1000 : ℚ) : ℝ) ≤ ((-214558133/100000000 : ℚ) : ℝ) :=
    log_encl _ _ _ (by decide +kernel)
  have hx' : ((-12443009/100000000 : ℚ) : ℝ) ≤ log ((883/1000 : ℚ) : ℝ) ∧ log ((883/1000 : ℚ) : ℝ) ≤ ((-6221503/50000000 : ℚ) : ℝ) :=
    log_encl _ _ _ (by decide +kernel)
  have hu : ((-78947861/50000000 : ℚ) : ℝ) ≤ log ((20619/100000 : ℚ) : ℝ) ∧ log ((20619/100000 : ℚ) : ℝ) ≤ ((-157895719/100000000 : ℚ) : ℝ) :=
    log_encl _ _ _ (by decide +kernel)
  have hu' : ((-5772779/25000000 : ℚ) : ℝ) ≤ log ((79381/100000 : ℚ) : ℝ) ∧ log ((79381/100000 : ℚ) : ℝ) ≤ ((-23091113/100000000 : ℚ) : ℝ) :=
    log_encl _ _ _ (by decide +kernel)
  have hw : ((38142989/50000000 : ℚ) : ℝ) ≤ log ((5361/2500 : ℚ) : ℝ) ∧ log ((5361/2500 : ℚ) : ℝ) ≤ ((76285981/100000000 : ℚ) : ℝ) :=
    log_encl _ _ _ (by decide +kernel)
  have ht : ((-24189601/25000000 : ℚ) : ℝ) ≤ log ((19/50 : ℚ) : ℝ) ∧ log ((19/50 : ℚ) : ℝ) ≤ ((-96758401/100000000 : ℚ) : ℝ) :=
    log_encl _ _ _ (by decide +kernel)
  push_cast at hx hx' hu hu' hw ht
  have hB : Bn (19/50) = log (5361/2500) - 722/5361 * log (19/50) := by
    unfold Bn
    congr 2 <;> norm_num
  have eu : (1 : ℝ) - 20619/100000 = 79381/100000 := by norm_num
  have ex : (1 : ℝ) - 117/1000 = 883/1000 := by norm_num
  refine cell (tl := 61/200) (tr := 19/50) (D := 83721/296242) (x := 117/1000) (u := 20619/100000)
    (L := 10031/5000) hm hH (by norm_num) hl hr (by norm_num) (by unfold mt; norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_
  · rw [hB]; linarith
  · rw [hB, eu]; linarith
  · rw [hB, eu]; linarith
  · rw [ex]; linarith
  · linarith

theorem cell_3 {q : Tail} {t : ℝ} (hm : q.m = mt t) (hH : q.H ≤ Bt t)
    (hl : (19/50 : ℝ) ≤ t) (hr : t ≤ (91/200 : ℝ)) : Good (2212/10000) q := by
  have l2 := log_two_encl
  have hx : ((-11221581/5000000 : ℚ) : ℝ) ≤ log ((53/500 : ℚ) : ℝ) ∧ log ((53/500 : ℚ) : ℝ) ≤ ((-224431617/100000000 : ℚ) : ℝ) :=
    log_encl _ _ _ (by decide +kernel)
  have hx' : ((-1400619/12500000 : ℚ) : ℝ) ≤ log ((447/500 : ℚ) : ℝ) ∧ log ((447/500 : ℚ) : ℝ) ≤ ((-11204949/100000000 : ℚ) : ℝ) :=
    log_encl _ _ _ (by decide +kernel)
  have hu : ((-160042863/100000000 : ℚ) : ℝ) ≤ log ((20181/100000 : ℚ) : ℝ) ∧ log ((20181/100000 : ℚ) : ℝ) ≤ ((-8002143/5000000 : ℚ) : ℝ) :=
    log_encl _ _ _ (by decide +kernel)
  have hu' : ((-22540863/100000000 : ℚ) : ℝ) ≤ log ((79819/100000 : ℚ) : ℝ) ∧ log ((79819/100000 : ℚ) : ℝ) ≤ ((-1127043/5000000 : ℚ) : ℝ) :=
    log_encl _ _ _ (by decide +kernel)
  have hw : ((618473/781250 : ℚ) : ℝ) ≤ log ((88281/40000 : ℚ) : ℝ) ∧ log ((88281/40000 : ℚ) : ℝ) ≤ ((79164547/100000000 : ℚ) : ℝ) :=
    log_encl _ _ _ (by decide +kernel)
  have ht : ((-19686447/25000000 : ℚ) : ℝ) ≤ log ((91/200 : ℚ) : ℝ) ∧ log ((91/200 : ℚ) : ℝ) ≤ ((-15749157/20000000 : ℚ) : ℝ) :=
    log_encl _ _ _ (by decide +kernel)
  push_cast at hx hx' hu hu' hw ht
  have hB : Bn (91/200) = log (88281/40000) - 16562/88281 * log (91/200) := by
    unfold Bn
    congr 2 <;> norm_num
  have eu : (1 : ℝ) - 20181/100000 = 79819/100000 := by norm_num
  have ex : (1 : ℝ) - 53/500 = 447/500 := by norm_num
  refine cell (tl := 19/50) (tr := 91/200) (D := 5361/19522) (x := 53/500) (u := 20181/100000)
    (L := 21059/10000) hm hH (by norm_num) hl hr (by norm_num) (by unfold mt; norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_
  · rw [hB]; linarith
  · rw [hB, eu]; linarith
  · rw [hB, eu]; linarith
  · rw [ex]; linarith
  · linarith

theorem cell_4 {q : Tail} {t : ℝ} (hm : q.m = mt t) (hH : q.H ≤ Bt t)
    (hl : (91/200 : ℝ) ≤ t) (hr : t ≤ (27/50 : ℝ)) : Good (2212/10000) q := by
  have l2 := log_two_encl
  have hx : ((-116139391/50000000 : ℚ) : ℝ) ≤ log ((49/500 : ℚ) : ℝ) ∧ log ((49/500 : ℚ) : ℝ) ≤ ((-232278779/100000000 : ℚ) : ℝ) :=
    log_encl _ _ _ (by decide +kernel)
  have hx' : ((-10314077/100000000 : ℚ) : ℝ) ≤ log ((451/500 : ℚ) : ℝ) ∧ log ((451/500 : ℚ) : ℝ) ≤ ((-5157037/50000000 : ℚ) : ℝ) :=
    log_encl _ _ _ (by decide +kernel)
  have hu : ((-161923577/100000000 : ℚ) : ℝ) ≤ log ((3961/20000 : ℚ) : ℝ) ∧ log ((3961/20000 : ℚ) : ℝ) ≤ ((-80961787/50000000 : ℚ) : ℝ) :=
    log_encl _ _ _ (by decide +kernel)
  have hu' : ((-22070903/100000000 : ℚ) : ℝ) ≤ log ((16039/20000 : ℚ) : ℝ) ∧ log ((16039/20000 : ℚ) : ℝ) ≤ ((-220709/1000000 : ℚ) : ℝ) :=
    log_encl _ _ _ (by decide +kernel)
  have hw : ((3317001/4000000 : ℚ) : ℝ) ≤ log ((5729/2500 : ℚ) : ℝ) ∧ log ((5729/2500 : ℚ) : ℝ) ≤ ((20731257/25000000 : ℚ) : ℝ) :=
    log_encl _ _ _ (by decide +kernel)
  have ht : ((-12323723/20000000 : ℚ) : ℝ) ≤ log ((27/50 : ℚ) : ℝ) ∧ log ((27/50 : ℚ) : ℝ) ≤ ((-15404653/25000000 : ℚ) : ℝ) :=
    log_encl _ _ _ (by decide +kernel)
  push_cast at hx hx' hu hu' hw ht
  have hB : Bn (27/50) = log (5729/2500) - 1458/5729 * log (27/50) := by
    unfold Bn
    congr 2 <;> norm_num
  have eu : (1 : ℝ) - 3961/20000 = 16039/20000 := by norm_num
  have ex : (1 : ℝ) - 49/500 = 451/500 := by norm_num
  refine cell (tl := 91/200) (tr := 27/50) (D := 88281/329362) (x := 49/500) (u := 3961/20000)
    (L := 21907/10000) hm hH (by norm_num) hl hr (by norm_num) (by unfold mt; norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_
  · rw [hB]; linarith
  · rw [hB, eu]; linarith
  · rw [hB, eu]; linarith
  · rw [ex]; linarith
  · linarith

theorem cell_5 {q : Tail} {t : ℝ} (hm : q.m = mt t) (hH : q.H ≤ Bt t)
    (hl : (27/50 : ℝ) ≤ t) (hr : t ≤ (127/200 : ℝ)) : Good (2212/10000) q := by
  have l2 := log_two_encl
  have hx : ((-3728073/1562500 : ℚ) : ℝ) ≤ log ((23/250 : ℚ) : ℝ) ∧ log ((23/250 : ℚ) : ℝ) ≤ ((-238596669/100000000 : ℚ) : ℝ) :=
    log_encl _ _ _ (by decide +kernel)
  have hx' : ((-2412773/25000000 : ℚ) : ℝ) ≤ log ((227/250 : ℚ) : ℝ) ∧ log ((227/250 : ℚ) : ℝ) ≤ ((-9651089/100000000 : ℚ) : ℝ) :=
    log_encl _ _ _ (by decide +kernel)
  have hu : ((-654847/400000 : ℚ) : ℝ) ≤ log ((9727/50000 : ℚ) : ℝ) ∧ log ((9727/50000 : ℚ) : ℝ) ≤ ((-163711747/100000000 : ℚ) : ℝ) :=
    log_encl _ _ _ (by decide +kernel)
  have hu' : ((-865367/4000000 : ℚ) : ℝ) ≤ log ((40273/50000 : ℚ) : ℝ) ∧ log ((40273/50000 : ℚ) : ℝ) ≤ ((-5408543/25000000 : ℚ) : ℝ) :=
    log_encl _ _ _ (by decide +kernel)
  have hw : ((87681157/100000000 : ℚ) : ℝ) ≤ log ((96129/40000 : ℚ) : ℝ) ∧ log ((96129/40000 : ℚ) : ℝ) ≤ ((2192029/2500000 : ℚ) : ℝ) :=
    log_encl _ _ _ (by decide +kernel)
  have ht : ((-4541303/10000000 : ℚ) : ℝ) ≤ log ((127/200 : ℚ) : ℝ) ∧ log ((127/200 : ℚ) : ℝ) ≤ ((-45413027/100000000 : ℚ) : ℝ) :=
    log_encl _ _ _ (by decide +kernel)
  push_cast at hx hx' hu hu' hw ht
  have hB : Bn (127/200) = log (96129/40000) - 32258/96129 * log (127/200) := by
    unfold Bn
    congr 2 <;> norm_num
  have eu : (1 : ℝ) - 9727/50000 = 40273/50000 := by norm_num
  have ex : (1 : ℝ) - 23/250 = 227/250 := by norm_num
  refine cell (tl := 27/50) (tr := 127/200) (D := 5729/21858) (x := 23/250) (u := 9727/50000)
    (L := 22693/10000) hm hH (by norm_num) hl hr (by norm_num) (by unfold mt; norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_
  · rw [hB]; linarith
  · rw [hB, eu]; linarith
  · rw [hB, eu]; linarith
  · rw [ex]; linarith
  · linarith

theorem cell_6 {q : Tail} {t : ℝ} (hm : q.m = mt t) (hH : q.H ≤ Bt t)
    (hl : (127/200 : ℝ) ≤ t) (hr : t ≤ (3/4 : ℝ)) : Good (2212/10000) q := by
  have l2 := log_two_encl
  have hx : ((-122092359/50000000 : ℚ) : ℝ) ≤ log ((87/1000 : ℚ) : ℝ) ∧ log ((87/1000 : ℚ) : ℝ) ≤ ((-48836943/20000000 : ℚ) : ℝ) :=
    log_encl _ _ _ (by decide +kernel)
  have hx' : ((-9101941/100000000 : ℚ) : ℝ) ≤ log ((913/1000 : ℚ) : ℝ) ∧ log ((913/1000 : ℚ) : ℝ) ≤ ((-4550969/50000000 : ℚ) : ℝ) :=
    log_encl _ _ _ (by decide +kernel)
  have hu : ((-41317771/25000000 : ℚ) : ℝ) ≤ log ((19153/100000 : ℚ) : ℝ) ∧ log ((19153/100000 : ℚ) : ℝ) ≤ ((-165271081/100000000 : ℚ) : ℝ) :=
    log_encl _ _ _ (by decide +kernel)
  have hu' : ((-5315293/25000000 : ℚ) : ℝ) ≤ log ((80847/100000 : ℚ) : ℝ) ∧ log ((80847/100000 : ℚ) : ℝ) ≤ ((-21261169/100000000 : ℚ) : ℝ) :=
    log_encl _ _ _ (by decide +kernel)
  have hw : ((94098333/100000000 : ℚ) : ℝ) ≤ log ((41/16 : ℚ) : ℝ) ∧ log ((41/16 : ℚ) : ℝ) ≤ ((2940573/3125000 : ℚ) : ℝ) :=
    log_encl _ _ _ (by decide +kernel)
  have ht : ((-28768209/100000000 : ℚ) : ℝ) ≤ log ((3/4 : ℚ) : ℝ) ∧ log ((3/4 : ℚ) : ℝ) ≤ ((-14384103/50000000 : ℚ) : ℝ) :=
    log_encl _ _ _ (by decide +kernel)
  push_cast at hx hx' hu hu' hw ht
  have hB : Bn (3/4) = log (41/16) - 18/41 * log (3/4) := by
    unfold Bn
    congr 2 <;> norm_num
  have eu : (1 : ℝ) - 19153/100000 = 80847/100000 := by norm_num
  have ex : (1 : ℝ) - 87/1000 = 913/1000 := by norm_num
  refine cell (tl := 127/200) (tr := 3/4) (D := 96129/373858) (x := 87/1000) (u := 19153/100000)
    (L := 5843/2500) hm hH (by norm_num) hl hr (by norm_num) (by unfold mt; norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_
  · rw [hB]; linarith
  · rw [hB, eu]; linarith
  · rw [hB, eu]; linarith
  · rw [ex]; linarith
  · linarith

theorem cell_7 {q : Tail} {t : ℝ} (hm : q.m = mt t) (hH : q.H ≤ Bt t)
    (hl : (3/4 : ℝ) ≤ t) (hr : t ≤ (1 : ℝ)) : Good (2212/10000) q := by
  have l2 := log_two_encl
  have hx : ((-50020721/20000000 : ℚ) : ℝ) ≤ log ((41/500 : ℚ) : ℝ) ∧ log ((41/500 : ℚ) : ℝ) ≤ ((-125051801/50000000 : ℚ) : ℝ) :=
    log_encl _ _ _ (by decide +kernel)
  have hx' : ((-855579/10000000 : ℚ) : ℝ) ≤ log ((459/500 : ℚ) : ℝ) ∧ log ((459/500 : ℚ) : ℝ) ≤ ((-8555787/100000000 : ℚ) : ℝ) :=
    log_encl _ _ _ (by decide +kernel)
  have hu : ((-83289833/50000000 : ℚ) : ℝ) ≤ log ((2363/12500 : ℚ) : ℝ) ∧ log ((2363/12500 : ℚ) : ℝ) ≤ ((-166579663/100000000 : ℚ) : ℝ) :=
    log_encl _ _ _ (by decide +kernel)
  have hu' : ((-2619207/12500000 : ℚ) : ℝ) ≤ log ((10137/12500 : ℚ) : ℝ) ∧ log ((10137/12500 : ℚ) : ℝ) ≤ ((-20953653/100000000 : ℚ) : ℝ) :=
    log_encl _ _ _ (by decide +kernel)
  have hw : ((109861227/100000000 : ℚ) : ℝ) ≤ log ((3 : ℚ) : ℝ) ∧ log ((3 : ℚ) : ℝ) ≤ ((10986123/10000000 : ℚ) : ℝ) :=
    log_encl _ _ _ (by decide +kernel)
  push_cast at hx hx' hu hu' hw
  have hB : Bn (1) = log (3) - 0 := by
    unfold Bn
    norm_num
  have eu : (1 : ℝ) - 2363/12500 = 10137/12500 := by norm_num
  have ex : (1 : ℝ) - 41/500 = 459/500 := by norm_num
  refine cell (tl := 3/4) (tr := 1) (D := 41/162) (x := 41/500) (u := 2363/12500)
    (L := 23937/10000) hm hH (by norm_num) hl hr (by norm_num) (by unfold mt; norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_
  · rw [hB]; linarith
  · rw [hB, eu]; linarith
  · rw [hB, eu]; linarith
  · rw [ex]; linarith
  · linarith

/-- All tails with parameter at least `17/100`. -/
theorem cells_cover {q : Tail} {t : ℝ} (hm : q.m = mt t) (hH : q.H ≤ Bt t)
    (hl : (17/100 : ℝ) ≤ t) (hr : t ≤ 1) : Good (2212/10000) q := by
  rcases le_total t (47/200) with h0 | h0
  · exact cell_0 hm hH hl h0
  rcases le_total t (61/200) with h1 | h1
  · exact cell_1 hm hH h0 h1
  rcases le_total t (19/50) with h2 | h2
  · exact cell_2 hm hH h1 h2
  rcases le_total t (91/200) with h3 | h3
  · exact cell_3 hm hH h2 h3
  rcases le_total t (27/50) with h4 | h4
  · exact cell_4 hm hH h3 h4
  rcases le_total t (127/200) with h5 | h5
  · exact cell_5 hm hH h4 h5
  rcases le_total t (3/4) with h6 | h6
  · exact cell_6 hm hH h5 h6
  exact cell_7 hm hH h6 hr

end InfoTheory.PaperProofs.QubitPrivateQuantumGap
