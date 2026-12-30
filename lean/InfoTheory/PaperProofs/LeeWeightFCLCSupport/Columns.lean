module
public import InfoTheory.PaperProofs.LeeWeightFCLCSupport.Dichotomy

/-! Explicit cyclic columns, primal knots and dual price certificates. -/
@[expose] public section
noncomputable section

/-! ## Columns -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC.LP
open Finset
open scoped Classical
open InfoTheory.PaperProofs.SymbolPairFCC (bit lag lag_nonneg shift_sum)
variable {q : ℕ} [NeZero q]

/- Base-q packed periodic columns. Multiplicity counts all shifts. -/
structure Column where
  mult : ℕ
  len : ℕ
  x : ℕ
  y : ℕ

def digit (q z n i : ℕ) := z / q^(i%n) % q
def raw (q : ℕ) (c : Column) (i : ℕ) (a : Bool) := digit q (if a then c.y else c.x) c.len i
def entry (q : ℕ) (c : Column) (i : ℕ) (a : Bool) : ZMod q := ↑(raw q c i a)

def cyc (q : ℕ) (c : Column) (j : ℕ) (a b : Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => cyc q c j a b n + lw q (raw q c n a+q-raw q c (n+j) b)

def tally (l : List Column) := (l.map fun c => c.mult*c.len).sum
def score (q : ℕ) (l : List Column) (j : ℕ) (a b : Bool) :=
  (l.map fun c => c.mult * cyc q c j a b c.len).sum

theorem cyc_eval (c : Column) (j : ℕ) (a b : Bool) (n : ℕ) :
    (cyc q c j a b n:ℝ) = ∑ k ∈ range n, mismatch (entry q c) k (k+j) a b := by
  induction n with
  | zero => simp [cyc]
  | succ n ih =>
    rw [cyc,Nat.cast_add,ih,sum_range_succ]
    have hx : raw q c (n+j) b ≤ raw q c n a+q := by
      have h : raw q c (n+j) b < q := Nat.mod_lt _ (NeZero.pos q)
      omega
    unfold lw mismatch disagreement entry
    rw [← ZMod.val_natCast (n := q),← show ∀ x : ZMod q, lee x = min x.val (q-x.val) from fun _ => rfl]
    rw [Nat.cast_sub hx,Nat.cast_add,ZMod.natCast_self,add_zero]

theorem column (c : Column) {d : Mode} (hq : 2 ≤ q)
    (hd : d=.wt ∨ c.x=c.y) :
    Witness q d c.len 0 (fun j a b => cyc q c j a b c.len) := by
  let S : Fin c.len → Phase q := fun i j => entry q c (i.val+j)
  have hs (k : Fin c.len) (i H : ℕ) :
      Allowed d (window (S k) i H) ∧ indicator d (window (S k) i H)=0 := by
    rcases hd with rfl|hd
    · exact ⟨Or.inl rfl,by simp [indicator]⟩
    have he : BinEdge (window (S k) i H) := by
      intro u
      simp [window,S,entry,raw,hd]
    exact ⟨Or.inr (Or.inl he),indicator_zero hq d he⟩
  refine ⟨c.len,S,fun _ => 1,by simp,fun k i H => (hs k i H).1,?_,?_,by simp⟩
  · intro i H
    simp [(hs _ i H).2]
  intro i j _ a b
  have he (k : ℕ) : entry q c (k+c.len) = entry q c k := by
    funext a; simp [entry,raw,digit]
  have hv := shift_sum (N := c.len) (fun k => mismatch (entry q c) k (k+j) a b)
    (by intro k; unfold mismatch;rw [he,show k+c.len+j=k+j+c.len by omega,he]) i
  dsimp only; rw [cyc_eval,← hv,← Fin.sum_univ_eq_sum_range]
  simp only [S,mismatch,one_mul,← Nat.add_assoc]

theorem columns (l : List Column) {d : Mode} (hq : 2 ≤ q)
    (hd : ∀ c ∈ l, d=.wt ∨ c.x=c.y) :
    Witness q d (tally l) 0 (fun j a b => score q l j a b) := by
  induction l with
  | nil => refine ⟨0,Fin.elim0,Fin.elim0,?_ ,?_ ,?_ ,?_ ,?_⟩ <;> simp [score,tally]
  | cons c l ih =>
    have h := (column c hq (hd _ (by simp))).scale (Nat.cast_nonneg (α := ℝ) c.mult)
    simpa only [tally,score,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul,
      mul_zero,add_zero] using h.add (ih (fun z hz => hd _ (List.mem_cons_of_mem _ hz)))

theorem coupled_check (l : List Column) (A B H : ℕ) (hq : 2 ≤ q) (hB : 0 < B)
    (hH : 2*B ≤ A*H) (hp : ∀ j : Fin H, ∀ a b : Bool,
      2*B + A*bit a ≤ A*(j.val+1+bit b)+score q l (j.val+1) a b) :
    curve q .wt ((A:ℝ)/B) ≤ tally l / (B:ℝ) := by
  have hb : (0:ℝ) < B := by exact_mod_cast hB
  have h := (columns l (d := .wt) hq (by simp)).scale (show 0 ≤ 1/(B:ℝ) by positivity)
  rw [one_div,inv_mul_eq_div,mul_zero] at h
  apply h.bound (by positivity)
  intro j hj a b hpos
  have ht : j ≤ H := by
    by_contra! h
    have hx : (H:ℝ) ≤ lag j a b := by
      have hl : (H:ℝ)+1 ≤ j := by exact_mod_cast h
      unfold lag
      cases a <;> cases b <;> norm_num [bit] <;> linarith
    have hy : (2:ℝ) ≤ A/B*(H:ℝ) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hb];exact_mod_cast hH
    linarith [mul_le_mul_of_nonneg_left hx (show (0:ℝ) ≤ A/B by positivity)]
  have hn := hp ⟨j-1,by omega⟩ a b
  simp only [Nat.sub_add_cancel hj] at hn
  have he : 2*(B:ℝ) + (A:ℝ)*bit a ≤ A*((j:ℝ)+bit b)+score q l j a b := by exact_mod_cast hn
  unfold lag
  field_simp
  linarith

theorem sep_check (l : List Column) (A B H : ℕ) (hq : 2 ≤ q) (hB : 0 < B)
    (hH : 2*B ≤ A*H) (hd : ∀ c ∈ l, c.x=c.y)
    (hp : ∀ j : Fin H, 2*B ≤ A*(j.val+1)+score q l (j.val+1) false false) :
    curve q .sep ((A:ℝ)/B) ≤ ((A:ℝ)/B)/half q + tally l / (B:ℝ) := by
  have hb : (0:ℝ) < B := by exact_mod_cast hB
  have h := (columns l (d := .sep) hq (fun c hc => Or.inr (hd c hc))).scale (show 0 ≤ 1/(B:ℝ) by positivity)
  have he (j : ℕ) (a b : Bool) : score q l j a b = score q l j false false := by
    unfold score
    congr 1
    refine List.map_congr_left fun c hc => ?_
    have hx (k : ℕ) (a : Bool) : entry q c k a = entry q c k false := by simp [entry,raw,hd c hc]
    congr 1
    apply Nat.cast_injective (R := ℝ)
    simp only [cyc_eval,mismatch,hx _ a,hx _ b]
  simp only [one_div,inv_mul_eq_div,mul_zero,he] at h
  apply BinOffer.bound h hq (by positivity) le_rfl
  intro j hj hpos
  have ht : j ≤ H := by
    by_contra! hn
    have hy : (2:ℝ) ≤ A/B*(j:ℝ) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hb]
      exact_mod_cast hH.trans (Nat.mul_le_mul_left _ hn.le)
    linarith
  have hn := hp ⟨j-1,by omega⟩
  simp only [Nat.sub_add_cancel hj] at hn
  have hw : 2*(B:ℝ) ≤ A*(j:ℝ)+score q l j false false := by exact_mod_cast hn
  field_simp
  linarith

end InfoTheory.PaperProofs.LeeWeightFCLC.LP

/-! ## Knots -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC.LP
open Finset
open scoped Classical
open InfoTheory.PaperProofs.SymbolPairFCC (bit lag lag_nonneg shift_sum)
variable {q : ℕ} [NeZero q]

def packet_sep_3_2_5 : List Column := [
    ⟨4,3,21,21⟩,
    ⟨3,4,11,11⟩]

set_option maxRecDepth 4096 in
theorem sep_3_2_5 : curve 3 .sep (2/5) ≤ 2/1 := by
  have h := sep_check (q := 3) packet_sep_3_2_5 6 15 5
    (by decide) (by decide) (by decide) (by simp [packet_sep_3_2_5]) (by decide)
  have he : tally packet_sep_3_2_5 = 24 := by decide
  rw [he] at h
  norm_num [half] at h ⊢
  exact h

def packet_sep_3_1_5 : List Column := [
    ⟨1,16,9111840,9111840⟩,
    ⟨3,8,1319,1319⟩]

set_option maxRecDepth 4096 in
theorem sep_3_1_5 : curve 3 .sep (1/5) ≤ 11/5 := by
  have h := sep_check (q := 3) packet_sep_3_1_5 4 20 10
    (by decide) (by decide) (by decide) (by simp [packet_sep_3_1_5]) (by decide)
  have he : tally packet_sep_3_1_5 = 40 := by decide
  rw [he] at h
  norm_num [half] at h ⊢
  exact h

def packet_sep_3_1_8 : List Column := [
    ⟨2,3,21,21⟩,
    ⟨3,10,34122,34122⟩,
    ⟨15,6,534,534⟩,
    ⟨6,30,175836457710012,175836457710012⟩,
    ⟨2,57,449544340351435392458560371,449544340351435392458560371⟩]

set_option maxRecDepth 4096 in
theorem sep_3_1_8 : curve 3 .sep (1/8) ≤ 37/16 := by
  have h := sep_check (q := 3) packet_sep_3_1_8 24 192 16
    (by decide) (by decide) (by decide) (by simp [packet_sep_3_1_8]) (by decide)
  have he : tally packet_sep_3_1_8 = 420 := by decide
  rw [he] at h
  norm_num [half] at h ⊢
  exact h

def packet_sep_3_1_12 : List Column := [
    ⟨814,3,21,21⟩,
    ⟨404,9,15015,15015⟩,
    ⟨3,6,534,534⟩,
    ⟨270,15,6156723,6156723⟩,
    ⟨1356,15,4108143,4108143⟩,
    ⟨182,63,1121343859620473111303836479129,1121343859620473111303836479129⟩,
    ⟨218,48,58512705830458108177440,58512705830458108177440⟩]

set_option maxRecDepth 4096 in
theorem sep_3_1_12 : curve 3 .sep (1/12) ≤ 29/12 := by
  have h := sep_check (q := 3) packet_sep_3_1_12 1872 22464 24
    (by decide) (by decide) (by decide) (by simp [packet_sep_3_1_12]) (by decide)
  have he : tally packet_sep_3_1_12 = 52416 := by decide
  rw [he] at h
  norm_num [half] at h ⊢
  exact h

def packet_sep_3_5609_92541 : List Column := [
    ⟨3666,9,15015,15015⟩,
    ⟨9153,6,534,534⟩,
    ⟨1280,9,19305,19305⟩,
    ⟨5487,18,251388306,251388306⟩,
    ⟨4850,54,37396580255269545790903332,37396580255269545790903332⟩,
    ⟨30,57,919195180987534445652334941,919195180987534445652334941⟩,
    ⟨16308,18,314645322,314645322⟩,
    ⟨5226,84,8683499626648706034649899018488643357000,8683499626648706034649899018488643357000⟩,
    ⟨1548,98,35847566833777291835167845636257715148896356166,35847566833777291835167845636257715148896356166⟩]

set_option maxRecDepth 4096 in
theorem sep_3_5609_92541 : curve 3 .sep (5609/92541) ≤ 229949/92541 := by
  have h := sep_check (q := 3) packet_sep_3_5609_92541 33654 555246 33
    (by decide) (by decide) (by decide) (by simp [packet_sep_3_5609_92541]) (by decide)
  have he : tally packet_sep_3_5609_92541 = 1346040 := by decide
  rw [he] at h
  norm_num [half] at h ⊢
  exact h

def packet_sep_3_29024_478951 : List Column := [
    ⟨9598,9,15015,15015⟩,
    ⟨23889,6,534,534⟩,
    ⟨3530,9,19305,19305⟩,
    ⟨14136,18,251388306,251388306⟩,
    ⟨70,60,36412818077729484674344927800,36412818077729484674344927800⟩,
    ⟨12500,54,37396580255269545790903332,37396580255269545790903332⟩,
    ⟨42324,18,314645322,314645322⟩,
    ⟨13558,84,8683499626648706034649899018488643357000,8683499626648706034649899018488643357000⟩,
    ⟨3954,98,35847566833777291835167845636257715148896356166,35847566833777291835167845636257715148896356166⟩]

set_option maxRecDepth 4096 in
theorem sep_3_29024_478951 : curve 3 .sep (29024/478951) ≤ 108194/43541 := by
  have h := sep_check (q := 3) packet_sep_3_29024_478951 87072 1436853 34
    (by decide) (by decide) (by decide) (by simp [packet_sep_3_29024_478951]) (by decide)
  have he : tally packet_sep_3_29024_478951 = 3483330 := by decide
  rw [he] at h
  norm_num [half] at h ⊢
  exact h

def packet_wt_3_1_3 : List Column := [
    ⟨10,3,12,24⟩,
    ⟨5,4,5,23⟩,
    ⟨1,4,39,60⟩,
    ⟨7,4,57,66⟩,
    ⟨4,5,178,177⟩]

set_option maxRecDepth 4096 in
theorem wt_3_1_3 : curve 3 .wt (1/3) ≤ 2/1 := by
  have h := coupled_check (q := 3) packet_wt_3_1_3 17 51 6
    (by decide) (by decide) (by decide) (by decide)
  have he : tally packet_wt_3_1_3 = 102 := by decide
  rw [he] at h
  norm_num [half] at h ⊢
  exact h

def packet_wt_3_2_11 : List Column := [
    ⟨704,3,21,21⟩,
    ⟨42,5,105,102⟩,
    ⟨72,6,257,71⟩,
    ⟨324,7,1605,1584⟩,
    ⟨162,10,11635,11530⟩,
    ⟨282,12,80614,467704⟩,
    ⟨408,5,75,66⟩,
    ⟨462,7,857,884⟩,
    ⟨108,7,1554,879⟩]

set_option maxRecDepth 4096 in
theorem wt_3_2_11 : curve 3 .wt (2/11) ≤ 24/11 := by
  have h := coupled_check (q := 3) packet_wt_3_2_11 1338 7359 11
    (by decide) (by decide) (by decide) (by decide)
  have he : tally packet_wt_3_2_11 = 16056 := by decide
  rw [he] at h
  norm_num [half] at h ⊢
  exact h

def packet_wt_3_1_8 : List Column := [
    ⟨24,9,15015,17043⟩,
    ⟨21,6,210,210⟩,
    ⟨81,12,446616,446616⟩,
    ⟨8,27,2722729240569,5828019375087⟩,
    ⟨7,24,80703970320,80703970320⟩,
    ⟨72,3,6,16⟩,
    ⟨24,27,2183811497751,7267414007685⟩,
    ⟨3,10,47190,47190⟩,
    ⟨8,33,1610928459656013,1603302819124791⟩,
    ⟨9,12,165288,165288⟩,
    ⟨90,6,426,426⟩]

set_option maxRecDepth 4096 in
theorem wt_3_1_8 : curve 3 .wt (1/8) ≤ 73/32 := by
  have h := coupled_check (q := 3) packet_wt_3_1_8 192 1536 16
    (by decide) (by decide) (by decide) (by decide)
  have he : tally packet_wt_3_1_8 = 3504 := by decide
  rw [he] at h
  norm_num [half] at h ⊢
  exact h

def packet_sep_5_3_7 : List Column := [
    ⟨4,5,2110,2110⟩,
    ⟨1,10,6303684,6303684⟩]

set_option maxRecDepth 4096 in
theorem sep_5_3_7 : curve 5 .sep (3/7) ≤ 15/14 := by
  have h := sep_check (q := 5) packet_sep_5_3_7 15 35 5
    (by decide) (by decide) (by decide) (by simp [packet_sep_5_3_7]) (by decide)
  have he : tally packet_sep_5_3_7 = 30 := by decide
  rw [he] at h
  norm_num [half] at h ⊢
  exact h

def packet_sep_5_6_35 : List Column := [
    ⟨61,5,2110,2110⟩,
    ⟨25,5,2902,2902⟩,
    ⟨75,10,7541180,7541180⟩,
    ⟨35,12,113510269,113510269⟩]

set_option maxRecDepth 4096 in
theorem sep_5_6_35 : curve 5 .sep (6/35) ≤ 43/35 := by
  have h := sep_check (q := 5) packet_sep_5_6_35 240 1400 12
    (by decide) (by decide) (by decide) (by simp [packet_sep_5_6_35]) (by decide)
  have he : tally packet_sep_5_6_35 = 1600 := by decide
  rw [he] at h
  norm_num [half] at h ⊢
  exact h

def packet_sep_5_702396_7369607 : List Column := [
    ⟨940548,5,2110,2110⟩,
    ⟨129742,50,80335824936213588820567554183731580,80335824936213588820567554183731580⟩,
    ⟨117882,55,261216497580780378952112653538742339630,261216497580780378952112653538742339630⟩,
    ⟨180106,75,23948719140318473962691231515973214703021580648587830,23948719140318473962691231515973214703021580648587830⟩,
    ⟨534115,20,55913504032980,55913504032980⟩,
    ⟨221510,15,27989212930,27989212930⟩,
    ⟨16005,100,5233178957776876553346860901503250600876910118780157495680367605595480,5233178957776876553346860901503250600876910118780157495680367605595480⟩]

set_option maxRecDepth 4096 in
theorem sep_5_702396_7369607 : curve 5 .sep (702396/7369607) ≤ 9708548/7369607 := by
  have h := sep_check (q := 5) packet_sep_5_702396_7369607 3511980 36848035 21
    (by decide) (by decide) (by decide) (by simp [packet_sep_5_702396_7369607]) (by decide)
  have he : tally packet_sep_5_702396_7369607 = 46786750 := by decide
  rw [he] at h
  norm_num [half] at h ⊢
  exact h

def packet_sep_5_2_21 : List Column := [
    ⟨4516778,5,2110,2110⟩,
    ⟨622642,50,80335824936213588820567554183731580,80335824936213588820567554183731580⟩,
    ⟨563062,55,261216497580780378952112653538742339630,261216497580780378952112653538742339630⟩,
    ⟨879152,75,23948719140318473962691231515973214703021580648587830,23948719140318473962691231515973214703021580648587830⟩,
    ⟨11102,85,40254537223111834039453500777411469552747450426037143040410,40254537223111834039453500777411469552747450426037143040410⟩,
    ⟨2580730,20,55913504032980,55913504032980⟩,
    ⟨1095930,15,27989212930,27989212930⟩,
    ⟨66970,100,5233178957776876553346860901503250600876910118780157495680367605595480,5233178957776876553346860901503250600876910118780157495680367605595480⟩]

set_option maxRecDepth 4096 in
theorem sep_5_2_21 : curve 5 .sep (2/21) ≤ 46960327/35643783 := by
  have h := sep_check (q := 5) packet_sep_5_2_21 16973230 178218915 21
    (by decide) (by decide) (by decide) (by simp [packet_sep_5_2_21]) (by decide)
  have he : tally packet_sep_5_2_21 = 226315020 := by decide
  rw [he] at h
  norm_num [half] at h ⊢
  exact h

def packet_wt_5_1_6 : List Column := [
    ⟨92998,5,2930,2930⟩,
    ⟨209236,5,2110,2110⟩,
    ⟨46350,5,1660,2420⟩,
    ⟨48840,6,5239,5239⟩,
    ⟨39750,6,4579,7579⟩,
    ⟨128940,6,13643,892⟩,
    ⟨42660,8,294972,16302⟩,
    ⟨16110,6,11165,13790⟩,
    ⟨5820,9,1613970,598220⟩,
    ⟨198150,7,53345,37720⟩,
    ⟨170445,6,10329,7229⟩]

set_option maxRecDepth 4096 in
theorem wt_5_1_6 : curve 5 .wt (1/6) ≤ 11/9 := by
  have h := coupled_check (q := 5) packet_wt_5_1_6 811110 4866660 12
    (by decide) (by decide) (by decide) (by decide)
  have he : tally packet_wt_5_1_6 = 5948140 := by decide
  rw [he] at h
  norm_num [half] at h ⊢
  exact h

def packet_wt_5_1_8 : List Column := [
    ⟨81285802,5,2930,2930⟩,
    ⟨8927049,5,2930,586⟩,
    ⟨132135735,5,2110,2110⟩,
    ⟨1932610,6,9757,9882⟩,
    ⟨23624635,6,2108,2108⟩,
    ⟨11635590,6,4898,4883⟩,
    ⟨11492405,9,1547037,1879068⟩,
    ⟨19764615,6,4643,5774⟩,
    ⟨37001230,7,2592,5837⟩,
    ⟨16947960,7,73242,66357⟩,
    ⟨1000180,10,2362525,5434198⟩,
    ⟨70185120,6,7134,10394⟩,
    ⟨144768575,7,53345,37720⟩,
    ⟨34978150,10,6122146,6060366⟩]

set_option maxRecDepth 4096 in
theorem wt_5_1_8 : curve 5 .wt (1/8) ≤ 107/84 := by
  have h := coupled_check (q := 5) packet_wt_5_1_8 365913975 2927311800 16
    (by decide) (by decide) (by decide) (by decide)
  have he : tally packet_wt_5_1_8 = 3728837650 := by decide
  rw [he] at h
  norm_num [half] at h ⊢
  exact h

def packet_sep_7_1_3 : List Column := [
    ⟨1,7,643335,643335⟩,
    ⟨1,7,500409,500409⟩]

set_option maxRecDepth 4096 in
theorem sep_7_1_3 : curve 7 .sep (1/3) ≤ 7/9 := by
  have h := sep_check (q := 7) packet_sep_7_1_3 7 21 6
    (by decide) (by decide) (by decide) (by simp [packet_sep_7_1_3]) (by decide)
  have he : tally packet_sep_7_1_3 = 14 := by decide
  rw [he] at h
  norm_num [half] at h ⊢
  exact h

def packet_sep_7_15_71 : List Column := [
    ⟨11,7,643335,643335⟩,
    ⟨22,7,500409,500409⟩,
    ⟨3,49,66144491090824781721568431998025632465391,66144491090824781721568431998025632465391⟩]

set_option maxRecDepth 4096 in
theorem sep_7_15_71 : curve 7 .sep (15/71) ≤ 59/71 := by
  have h := sep_check (q := 7) packet_sep_7_15_71 105 497 10
    (by decide) (by decide) (by decide) (by simp [packet_sep_7_15_71]) (by decide)
  have he : tally packet_sep_7_15_71 = 378 := by decide
  rw [he] at h
  norm_num [half] at h ⊢
  exact h

def packet_sep_7_75_374 : List Column := [
    ⟨50,7,643335,643335⟩,
    ⟨112,7,500409,500409⟩,
    ⟨15,49,66144491090824781721568431998025632465391,66144491090824781721568431998025632465391⟩,
    ⟨3,49,108949851727096460725379872615011894086223,108949851727096460725379872615011894086223⟩]

set_option maxRecDepth 4096 in
theorem sep_7_75_374 : curve 7 .sep (75/374) ≤ 313/374 := by
  have h := sep_check (q := 7) packet_sep_7_75_374 525 2618 10
    (by decide) (by decide) (by decide) (by simp [packet_sep_7_75_374]) (by decide)
  have he : tally packet_sep_7_75_374 = 2016 := by decide
  rw [he] at h
  norm_num [half] at h ⊢
  exact h

def packet_sep_7_45_238 : List Column := [
    ⟨40,7,643335,643335⟩,
    ⟨74,7,500409,500409⟩,
    ⟨15,14,544320997080,544320997080⟩,
    ⟨6,49,108949851727096460725379872615011894086223,108949851727096460725379872615011894086223⟩]

set_option maxRecDepth 4096 in
theorem sep_7_45_238 : curve 7 .sep (45/238) ≤ 201/238 := by
  have h := sep_check (q := 7) packet_sep_7_45_238 315 1666 11
    (by decide) (by decide) (by decide) (by simp [packet_sep_7_45_238]) (by decide)
  have he : tally packet_sep_7_45_238 = 1302 := by decide
  rw [he] at h
  norm_num [half] at h ⊢
  exact h

def packet_sep_7_6_35 : List Column := [
    ⟨4,7,643335,643335⟩,
    ⟨6,7,500409,500409⟩,
    ⟨2,49,108949851727096460725379872615011894086223,108949851727096460725379872615011894086223⟩,
    ⟨1,28,323528427361717513328400,323528427361717513328400⟩]

set_option maxRecDepth 4096 in
theorem sep_7_6_35 : curve 7 .sep (6/35) ≤ 6/7 := by
  have h := sep_check (q := 7) packet_sep_7_6_35 42 245 12
    (by decide) (by decide) (by decide) (by simp [packet_sep_7_6_35]) (by decide)
  have he : tally packet_sep_7_6_35 = 196 := by decide
  rw [he] at h
  norm_num [half] at h ⊢
  exact h

def packet_sep_7_1_6 : List Column := [
    ⟨41,7,643335,643335⟩,
    ⟨68,7,500409,500409⟩,
    ⟨29,49,108949851727096460725379872615011894086223,108949851727096460725379872615011894086223⟩,
    ⟨21,6,91840,91840⟩,
    ⟨19,28,323528427361717513328400,323528427361717513328400⟩]

set_option maxRecDepth 4096 in
theorem sep_7_1_6 : curve 7 .sep (1/6) ≤ 31/36 := by
  have h := sep_check (q := 7) packet_sep_7_1_6 588 3528 12
    (by decide) (by decide) (by decide) (by simp [packet_sep_7_1_6]) (by decide)
  have he : tally packet_sep_7_1_6 = 2842 := by decide
  rw [he] at h
  norm_num [half] at h ⊢
  exact h

end InfoTheory.PaperProofs.LeeWeightFCLC.LP

/-! ## Dual -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC.LP
open Finset
open scoped Classical
open InfoTheory.PaperProofs.SymbolPairFCC (bit lag lag_nonneg shift_sum)
variable {q : ℕ} [NeZero q]

/- Finite directed-edge certificate. Divide the integer potentials
and the nonnegative integer lag prices by their common denominator. -/
def Priced (q H : ℕ) (a b : ℝ) :=
  ∃ u : Fin H → ℝ, ∃ π : (Fin H → ZMod q) → ℝ,
    (∀ j, 0 ≤ u j) ∧
    a = 2*∑ j, u j ∧
    b = (∑ j, u j*j.val) + max 0 ((∑ j, u j)-1/half q) ∧
    ∀ z : Fin (H+1) → ZMod q,
      (∑ j, u j*disagreement (z 0) (z j.succ)) ≤
        1 + π (fun j => z j.castSucc) - π (fun j => z j.succ)

variable {H K : ℕ} {a b α : ℝ}
theorem Priced.bound (hq : 2 ≤ q) (ha : 0 < α) (h : Priced q H a b) :
    a-b*α ≤ curve q .sep α := by
  obtain ⟨u,π,hu,rfl,rfl,hπ⟩ := h
  let K := H+⌈2/α⌉₊+1
  have hk : 2/α < K := by unfold K; push_cast;linarith [Nat.le_ceil (2/α)]
  rw [curve_eq hq .sep ha hk]
  obtain ⟨m,⟨⟨hc,hd⟩,hs,ht⟩,he⟩ := cost_attained hq .sep K ha.le
  let v (j : Fin H) : Fin K := ⟨j.val,by unfold K;omega⟩
  let P (w : Fin K → Letter q) := π (fun j => w (v j) false)
  let x (w : Windows q K) (j : Fin H) := point w (j.val+1) true false
  let p := max 0 ((∑ j, u j)-1/half q)
  have hp : 0 ≤ p := le_max_left _ _
  have hx (w : Windows q K) :
      m w * (∑ j, u j*x w j) ≤ m w * (1 + P (src w)-P (dst w) + p*indicator .sep w) := by
    by_cases hw : Allowed .sep w
    · apply mul_le_mul_of_nonneg_left _ (hc.1 w)
      rcases hw with hw|hw|⟨_,hw⟩
      · contradiction
      · let z (i : Fin (H+1)) := w ⟨i.val,by unfold K;omega⟩ false
        have h₁ (j : Fin H) : x w j = disagreement (z 0) (z j.succ) := by
          simp only [x,point,hw 0, Nat.min_eq_left (show j.val+1 ≤ K by unfold K;omega)]
          rfl
        simp only [h₁,indicator_zero hq .sep hw,mul_zero,add_zero]
        exact hπ z
      · have h₁ (j : Fin H) : x w j = half q := by
          simp only [x,point,hw _ _,disagreement,tap_gap]
          simp
        have h₂ : P (src w) = P (dst w) := by
          simp [P,src,dst,hw _ _]
        have h₃ : (0:ℝ) < half q := by exact_mod_cast (show 0 < half q by unfold half;omega)
        have h₄ : (∑ j, u j) ≤ p+1/half q := sub_le_iff_le_add.mp (le_max_right _ _)
        simp only [h₁,← sum_mul,h₂,indicator,hw,and_self,ite_true]
        have hy := mul_le_mul_of_nonneg_right h₄ h₃.le
        rw [add_mul,div_mul_cancel₀ _ h₃.ne'] at hy
        linarith
    rw [hs w hw,zero_mul,zero_mul]
  have hub := sum_le_sum (s := univ) (fun w _ => hx w)
  have hd' (j : Fin H) :
      u j * (2-α*j.val) ≤ u j * value m (fun w => x w j) := by
    apply mul_le_mul_of_nonneg_left _ (hu j)
    simpa [lag,bit,x] using hd (j.val+1) (by omega) (by unfold K;omega) true false
  have hl := sum_le_sum (s := univ) (fun j _ => hd' j)
  have heq : (∑ j, u j * value m (fun w => x w j)) =
      ∑ w, m w * (∑ j, u j*x w j) := by
    simp only [value,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl (fun w _ => sum_congr rfl (fun j _ => mul_left_comm _ _ _))
  rw [heq] at hl
  have hy := hl.trans hub
  have hz := hc.2 P
  have ht' := mul_le_mul_of_nonneg_left ht hp
  change p * value m (indicator .sep) ≤ _ at ht'
  simp only [value,Function.comp_apply] at hz he ht'
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,hz,he] at hy
  rw [show (∑ w, m w * (p * indicator .sep w)) = p * ∑ w, m w * indicator .sep w by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_left_comm _ _ _] at hy
  rw [show (∑ j, u j*(α*j.val)) = α * ∑ j, u j*j.val by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_left_comm _ _ _,← sum_mul] at hy
  unfold p at *
  linarith

def SevenPotentials :=
  Priced 3 10 (284366/105235) (377399/105235) ∧
  Priced 5 8 (2491642/1697323) (5364155/3394646) ∧
  Priced 5 8 (1435678/972997) (3239833/1945994) ∧
  Priced 7 4 (46/49) (25/49) ∧
  Priced 7 5 (206/213) (415/639) ∧
  Priced 7 5 (33/34) (2/3) ∧
  Priced 7 5 (48/49) (5/7)

end InfoTheory.PaperProofs.LeeWeightFCLC.LP
