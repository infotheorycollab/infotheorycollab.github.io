import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Chain

/-!
# Periodic bin sequences for Theorem 7

Each hexadecimal integer is a parity row, read from low to high bit with
implicit zero padding to length r. The finite checks here are kernel reductions.
The last section contains base cases and generators of an additive construction,
using rows obtained by transposing the column blocks in Appendix B.
-/
noncomputable section
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy
namespace Books

def row (r x : ℕ) : Word r := fun i => x.testBit i.val

def pop (x : ℕ) : ℕ → ℕ :=
  Nat.rec 0 (fun i a => a + if x.testBit i then 1 else 0)

theorem row_dist (r x y : ℕ) :
    hammingDist (row r x) (row r y) = pop (x ^^^ y) r := by
  rw [hammingDist, Finset.card_filter]
  unfold row
  induction r with
  | zero => simp [pop]
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    change _ = pop (x ^^^ y) r + if (x ^^^ y).testBit r then 1 else 0
    rw [Nat.testBit_xor]
    have hx (a b : Bool) : (a ^^ b) = true ↔ a ≠ b := by cases a <;> cases b <;> decide
    simp only [hx]

def readRow (L : List ℕ) (i : ℕ) := L[i]?.getD 0

def check (T n r : ℕ) (L : List ℕ) : Bool :=
  decide (0 < L.length ∧ n ≤ T * L.length) &&
    (List.range L.length).all fun b =>
      (List.range b).all fun a =>
        decide (n ≤ T * min (b-a) (L.length-(b-a)) +
          pop (readRow L a ^^^ readRow L b) r)

theorem of_book {T n r : ℕ} (L : List ℕ) (hc : check T n r L = true) :
    Plan T n r := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hc
  let P := L.length
  have hp : 0 < P := hc.1.1
  let b := fun i => row r (readRow L i)
  refine ⟨fun i => b (i%P), ?_⟩
  intro x y hxy
  have bound {i j : ℕ} (h : i < j) (hj : j < P)
      (he : min (j-i) (P-(j-i)) ≤ y-x) :
      n ≤ T*(y-x) + hammingDist (b i) (b j) := by
    unfold b
    rw [row_dist]
    exact (hc.2 j hj i h).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ he) _)
  have hx := Nat.mod_lt x hp
  have hy := Nat.mod_lt y hp
  have hg : x%P < y%P ∧ y%P-x%P = y-x ∨ P + y%P ≤ y-x+x%P := by
    have h1 := Nat.mod_add_div x P
    have h2 := Nat.mod_add_div y P
    by_cases he : x/P = y/P
    · rw [he] at h1
      omega
    · have hl := Nat.div_le_div_right (c := P) hxy.le
      have hm := Nat.mul_le_mul_left P (show x/P+1 ≤ y/P by omega)
      rw [Nat.mul_succ] at hm
      omega
  rcases lt_trichotomy (x%P) (y%P) with h | h | h
  · exact bound h hy (by omega)
  · exact (hc.1.2.trans (Nat.mul_le_mul_left T (show P ≤ y-x by omega))).trans
      (Nat.le_add_right _ _)
  · rw [hammingDist_comm]
    exact bound h hx (by omega)

theorem slope1 : Plan 1 2 1 := by
  apply of_book
    [ 0x0, 0x1, 0x0, 0x1 ]
  decide +kernel

theorem slope2 : Plan 1 4 4 := by
  apply of_book
    [ 0x0, 0xd, 0x3, 0xe ]
  decide +kernel

theorem slope3 : Plan 1 6 7 := by
  apply of_book
    [ 0x0, 0x76, 0x59, 0x2a,
      0x35, 0x4c, 0x63, 0x1f ]
  decide +kernel

theorem slope4 : Plan 1 8 10 := by
  apply of_book
    [ 0x0, 0x3b6, 0x2cb, 0x155,
      0x1a8, 0x266, 0x31b, 0xfd ]
  decide +kernel

theorem step4 : Plan 3 24 30 := by
  apply of_book
    [ 0x0, 0x13f4fd3f, 0x2c7b1ec7, 0xf83e0f8,
      0x30cc330c, 0x19364d93, 0x26298a62, 0x5d1745d,
      0x3a5e97a5, 0x3daf6bda ]
  decide +kernel

theorem step5 : Plan 3 30 40 := by
  apply of_book
    [ 0x0, 0xffffffe000, 0xfff0001ffe, 0x800ffe1fe1,
      0x780f01f01f, 0x7e0f18c10, 0x67fece63ef, 0x98102f7b90,
      0xf419b0846e, 0x8be750fa61, 0x6f872f0d9f, 0x1078dff7ff ]
  decide +kernel

theorem step6 : Plan 3 36 50 := by
  apply of_book
    [ 0x0, 0x3fff83ffff000, 0x3f807ffc00ffc, 0x7c7b03fcfc3,
      0x204384f3c3c3f, 0x1fbc040c33333, 0x1fc3f80fcc0cc, 0x203ffff03a30c,
      0x3cf35cf0, 0x3fff8330cacf3, 0x3f807cc0f5f0f, 0x7c783f0f3ff,
      0x2043840000000, 0x1fbc07ffff000, 0x1fc3fbfc00ffc, 0x203fff03fcfc3,
      0xf3c3c3f, 0x3fff800c33333, 0x3f807c0fcc0cc, 0x7c7bf03a30c,
      0x204387cf35cf0, 0x1fbc0730cacf3, 0x1fc3f8c0f5f0f, 0x203ffc3f0f3ff ]
  decide +kernel

theorem step7 : Plan 3 42 60 := by
  apply of_book
    [ 0x0, 0xffffffe3ffc0000, 0xfffe001f803fff8, 0x1fffff03fe07,
      0xfc01f8000ff81ff, 0x3fe07e00e071c7, 0x3fff81c71c0e38, 0xfc0007ff81c7038,
      0x3fe38fc0, 0xffffffe381f8fc7, 0xfffe001c7e3f03f, 0x1fffc7fc7fff,
      0xfc01f8000000000, 0x3fe07e3ffc0000, 0x3fff81f803fff8, 0xfc0007fff03fe07,
      0xff81ff, 0xffffffe00e071c7, 0xfffe001c71c0e38, 0x1ffff81c7038,
      0xfc01f803fe38fc0, 0x3fe07e381f8fc7, 0x3fff81c7e3f03f, 0xfc0007fc7fc7fff ]
  decide +kernel

theorem step8 : Plan 3 48 70 := by
  apply of_book
    [ 0x0, 0x3ffffff8fff00000de, 0x3fff8007e00fffe16d, 0x7ffffc0ff81e73,
      0x3f007e0003fe07ff8b, 0xff81f80381c71fb4, 0xfffe071c7038e000, 0x3f0001ffe071c0e0de,
      0xff8e3f016d, 0x3ffffff8e07e3f1e73, 0x3fff80071f8fc0ff8b, 0x7fff1ff1ffffb4,
      0x3f007e000000000000, 0xff81f8fff00000de, 0xfffe07e00fffe16d, 0x3f0001fffc0ff81e73,
      0x3fe07ff8b, 0x3ffffff80381c71fb4, 0x3fff80071c7038e000, 0x7fffe071c0e0de,
      0x3f007e00ff8e3f016d, 0xff81f8e07e3f1e73, 0xfffe071f8fc0ff8b, 0x3f0001ff1ff1ffffb4 ]
  decide +kernel

theorem base1_1 : Plan 1 3 3 := by
  apply of_book
    [ 0x0, 0x5, 0x3, 0x6 ]
  decide +kernel

theorem base1_2 : Plan 1 5 6 := by
  apply of_book
    [ 0xb, 0x16, 0x2c, 0x19,
      0x32, 0x25 ]
  decide +kernel

theorem base1_3 : Plan 1 7 9 := by
  apply of_book
    [ 0x0, 0x1b6, 0xe9, 0x15a,
      0x15, 0x1ac, 0xf3, 0x14f ]
  decide +kernel

theorem base1_4 : Plan 1 9 13 := by
  apply of_book
    [ 0x0, 0x9f9, 0x163e, 0x7c5,
      0x1863, 0xc98, 0x1311, 0x2ee,
      0x1d2d, 0x1ed3 ]
  decide +kernel

theorem base1_5 : Plan 1 11 16 := by
  apply of_book
    [ 0x0, 0xffc0, 0xf03e, 0x8f39,
      0x4ce7, 0x32dd, 0x2b02, 0xd5b0,
      0xc64e, 0xb969, 0x2c9f, 0x53f7 ]
  decide +kernel

theorem base1_7 : Plan 1 15 23 := by
  apply of_book
    [ 0x0, 0x3fff, 0x1fc03f, 0x63c7c1,
      0x2cf8c6, 0x551958, 0xe2e21, 0x42f3ba,
      0x7d27cf, 0x50c805, 0x614d6, 0x397160,
      0x7b9cbb, 0x450b2e, 0x1ce65d, 0x666de1,
      0xbb388, 0x34b832, 0x5d5487, 0x42855e,
      0x334b25, 0x6970f8, 0x57ba4b, 0x7ccfb2 ]
  decide +kernel

theorem base2_8 : Plan 2 17 23 := by
  apply of_book
    [ 0x0, 0x27e9f9, 0x58f63e, 0x1f07c5,
      0x619863, 0x326c98, 0x4c5311, 0xba2ee,
      0x74bd2d, 0x7b5ed3 ]
  decide +kernel

theorem base2_9 : Plan 2 19 26 := by
  apply of_book
    [ 0x0, 0x13f4ff2, 0x2c7b1e9, 0xf83e1b,
      0x30cc307, 0x19364c0, 0x26298b2, 0x5d1769,
      0x3a5e95b, 0x3daf687 ]
  decide +kernel

theorem base2_10 : Plan 2 21 29 := by
  apply of_book
    [ 0x0, 0x1ffffc00, 0x1ff003fe, 0x100fe3f1,
      0xe0c1e0f, 0x1e39988, 0xdfb6477, 0x12145d70,
      0x1916a28e, 0x16e9c6c9, 0xaec39b7, 0x513ff7f ]
  decide +kernel

theorem base2_11 : Plan 2 23 33 := by
  apply of_book
    [ 0x0, 0x1fffffc00, 0x1ff8003fe, 0x1807fc3f1,
      0x70783a0f, 0x10f07b58c, 0xecc76c73, 0x13b8d960,
      0x1e320869b, 0x15cdc6a9c, 0xb83f15e7, 0x7c3ff7f ]
  decide +kernel

theorem base2_12 : Plan 2 25 36 := by
  apply of_book
    [ 0x0, 0x7fffff, 0x3ff8007ff, 0xc3f87f803,
      0x7c1f8781c, 0x9c63f81e1, 0xa38c89ee4, 0x65a136f3b,
      0xdad65324f, 0x241afd196, 0xcf67a0c50, 0x377c0abad,
      0x5881c75b8, 0xa3d17c467, 0x95aab1a82, 0x485e18378,
      0xe72d4719f, 0x3c808ee77, 0xce73f5420, 0x115423f89,
      0x23aa781f3, 0x9e4d5e25c, 0xf0fb87b27, 0xffb6b9cc8 ]
  decide +kernel

theorem base2_13 : Plan 2 27 39 := by
  apply of_book
    [ 0x0, 0x7e7ffff000, 0x79ff800ffc, 0x5607f8fe3,
      0x469c707c1f, 0x38830e7392, 0x3f5089c06d, 0x43afe1bb60,
      0x6ede048e, 0x7e39366cf1, 0x79c5399b9f, 0x512c7f77f,
      0x4680000000, 0x38fffff000, 0x3f7f800ffc, 0x43e07f8fe3,
      0x1c707c1f, 0x7e030e7392, 0x79d089c06d, 0x52fe1bb60,
      0x46eede048e, 0x38b9366cf1, 0x3f45399b9f, 0x4392c7f77f ]
  decide +kernel

theorem base2_14 : Plan 2 29 43 := by
  apply of_book
    [ 0x0, 0x7ffe7ffe000, 0x7fc17801ffe, 0x3f67e1fe1,
      0x7838941f81f, 0x7c6839e7dd, 0x67279860422, 0x18d9e87f3a0,
      0x7f8085c, 0x7ffe6799e63, 0x7fc114671df, 0x3f0bfefbf,
      0x78388000000, 0x7c6fffe000, 0x6727f801ffe, 0x18d9e7e1fe1,
      0x141f81f, 0x7ffe039e7dd, 0x7fc11860422, 0x3f687f3a0,
      0x7838ff8085c, 0x7c6e799e63, 0x672794671df, 0x18d98bfefbf ]
  decide +kernel

theorem base2_15 : Plan 2 31 46 := by
  apply of_book
    [ 0x0, 0x3fff8fffe000, 0x3fc07fc01ff8, 0x3f6e3e1f87,
      0x383891b1f87f, 0x7c71849c667, 0x7f8e0072198, 0x3807f7fc21e0,
      0xf8ade18, 0x3fff8572dd87, 0x3fc07a353a7f, 0x3f60cfe7ff,
      0x383890000000, 0x7c71fffe000, 0x7f8efc01ff8, 0x3807fe3e1f87,
      0x1b1f87f, 0x3fff8849c667, 0x3fc070072198, 0x3f67fc21e0,
      0x38389f8ade18, 0x7c71572dd87, 0x7f8ea353a7f, 0x3807f0cfe7ff ]
  decide +kernel

theorem base3_12 : Plan 3 25 33 := by
  apply of_book
    [ 0x0, 0x9fa7e9f9, 0x163d8f63e, 0x7c1f07c5,
      0x186619863, 0xc9b26c98, 0x1314c5311, 0x2e8ba2ee,
      0x1d2f4bd2d, 0x1ed7b5ed3 ]
  decide +kernel

theorem base3_13 : Plan 3 27 36 := by
  apply of_book
    [ 0x0, 0x4fd3f4ff2, 0xb1ec7b1e9, 0x3e0f83e1b,
      0xc330cc307, 0x64d9364c0, 0x98a6298b2, 0x1745d1769,
      0xe97a5e95b, 0xf6bdaf687 ]
  decide +kernel

theorem base3_14 : Plan 3 29 39 := by
  apply of_book
    [ 0x0, 0x27e9fa7fb6, 0x58f63d8f6d, 0x1f07c1f0e3,
      0x619866181f, 0x326c9b2600, 0x4c5314c5b6, 0xba2e8bb6d,
      0x74bd2f4ae3, 0x7b5ed7b41f ]
  decide +kernel

theorem base3_15 : Plan 3 31 43 := by
  apply of_book
    [ 0x0, 0x7ffffffc000, 0x7ffc0003ffe, 0x4003ff83fe1,
      0x3e03c07a01f, 0x21f8387df00, 0x1dffb7850fd, 0x430447facc2,
      0x78c64804b3e, 0x263bbf82703, 0x5f31c07d4fd, 0xcc3fffbff ]
  decide +kernel

theorem base3_16 : Plan 3 33 46 := by
  apply of_book
    [ 0x0, 0x3fffffff8000, 0x3fff00007ffc, 0x3000fff87fc3,
      0xf80f807e03f, 0x7e07c61832, 0x2f79c73987cd, 0x188738375780,
      0x36413cc8a87c, 0x31bec2e1fc43, 0x6bcf31e0bbf, 0x9430dfff7ff ]
  decide +kernel

theorem base3_17 : Plan 3 35 49 := by
  apply of_book
    [ 0x0, 0x1fffffffe0000, 0x1fffc0001fffc, 0x18003ffc1ff83,
      0x7c03c03f807f, 0x3f83c3e7c42, 0x63ffb3c003bd, 0x19c0443fc63c0,
      0x1fb047c039c3c, 0x1cfb8f83fa03, 0x1c6e3c07c1dff, 0x211c3fffe7ff ]
  decide +kernel

theorem base3_18 : Plan 3 37 53 := by
  apply of_book
    [ 0x0, 0x1fffc1ffff8001, 0x1fc03ffe007fe2, 0x3e3d81fe7e1d,
      0x1021c279e1e1fe, 0xfde020619999f, 0xfe1fc07e60660, 0x101ffff81d1861,
      0x1e79ae782, 0x1fffc19865679d, 0x1fc03e607af87e, 0x3e3c1f879fff,
      0x1021c200000000, 0xfde03ffff8001, 0xfe1fdfe007fe2, 0x101fff81fe7e1d,
      0x79e1e1fe, 0x1fffc00619999f, 0x1fc03e07e60660, 0x3e3df81d1861,
      0x1021c3e79ae782, 0xfde039865679d, 0xfe1fc607af87e, 0x101ffe1f879fff ]
  decide +kernel

theorem base3_19 : Plan 3 39 56 := by
  apply of_book
    [ 0x0, 0xfffe0ffffc000b, 0xfe01fff003ff15, 0x1f1ec0ff3f0e6,
      0x810e13cf0f0ff8, 0x7ef01030ccccff, 0x7f0fe03f303300, 0x80ffffc0e8c30b,
      0xf3cd73c15, 0xfffe0cc32b3ce6, 0xfe01f303d7c3f8, 0x1f1e0fc3cffff,
      0x810e1000000000, 0x7ef01ffffc000b, 0x7f0feff003ff15, 0x80fffc0ff3f0e6,
      0x3cf0f0ff8, 0xfffe0030ccccff, 0xfe01f03f303300, 0x1f1efc0e8c30b,
      0x810e1f3cd73c15, 0x7ef01cc32b3ce6, 0x7f0fe303d7c3f8, 0x80fff0fc3cffff ]
  decide +kernel

theorem base3_20 : Plan 3 41 59 := by
  apply of_book
    [ 0x0, 0x7fff07fffe0005b, 0x7f00fff801ff8ad, 0xf8f607f9f8736,
      0x408709e78787fc7, 0x3f78081866667f8, 0x3f87f01f9819800, 0x407fffe0746185b,
      0x79e6b9e0ad, 0x7fff0661959e736, 0x7f00f981ebe1fc7, 0xf8f07e1e7fff8,
      0x408708000000000, 0x3f780ffffe0005b, 0x3f87f7f801ff8ad, 0x407ffe07f9f8736,
      0x1e78787fc7, 0x7fff001866667f8, 0x7f00f81f9819800, 0xf8f7e0746185b,
      0x40870f9e6b9e0ad, 0x3f780e61959e736, 0x3f87f181ebe1fc7, 0x407ff87e1e7fff8 ]
  decide +kernel

theorem base3_21 : Plan 3 43 63 := by
  apply of_book
    [ 0x0, 0x7ffffff1ffe00001, 0x7fff000fc01fffc2, 0xfffff81ff03d,
      0x7e00fc0007fc0ffe, 0x1ff03f007038e3f, 0x1fffc0e38e071c0, 0x7e0003ffc0e381c1,
      0x1ff1c7e02, 0x7ffffff1c0fc7e3d, 0x7fff000e3f1f81fe, 0xfffe3fe3ffff,
      0x7e00fc0000000000, 0x1ff03f1ffe00001, 0x1fffc0fc01fffc2, 0x7e0003fff81ff03d,
      0x7fc0ffe, 0x7ffffff007038e3f, 0x7fff000e38e071c0, 0xffffc0e381c1,
      0x7e00fc01ff1c7e02, 0x1ff03f1c0fc7e3d, 0x1fffc0e3f1f81fe, 0x7e0003fe3fe3ffff ]
  decide +kernel

theorem base3_22 : Plan 3 45 66 := by
  apply of_book
    [ 0x0, 0x3ffffff8fff00000b, 0x3fff8007e00fffe15, 0x7ffffc0ff81e6,
      0x3f007e0003fe07ff8, 0xff81f80381c71ff, 0xfffe071c7038e00, 0x3f0001ffe071c0e0b,
      0xff8e3f015, 0x3ffffff8e07e3f1e6, 0x3fff80071f8fc0ff8, 0x7fff1ff1fffff,
      0x3f007e00000000000, 0xff81f8fff00000b, 0xfffe07e00fffe15, 0x3f0001fffc0ff81e6,
      0x3fe07ff8, 0x3ffffff80381c71ff, 0x3fff80071c7038e00, 0x7fffe071c0e0b,
      0x3f007e00ff8e3f015, 0xff81f8e07e3f1e6, 0xfffe071f8fc0ff8, 0x3f0001ff1ff1fffff ]
  decide +kernel

theorem base3_23 : Plan 3 47 69 := by
  apply of_book
    [ 0x0, 0x1ffffffc7ff800005b, 0x1fffc003f007fff0ad, 0x3ffffe07fc0f36,
      0x1f803f0001ff03ffc7, 0x7fc0fc01c0e38ff8, 0x7fff038e381c7000, 0x1f8000fff038e0705b,
      0x7fc71f80ad, 0x1ffffffc703f1f8f36, 0x1fffc0038fc7e07fc7, 0x3fff8ff8fffff8,
      0x1f803f000000000000, 0x7fc0fc7ff800005b, 0x7fff03f007fff0ad, 0x1f8000fffe07fc0f36,
      0x1ff03ffc7, 0x1ffffffc01c0e38ff8, 0x1fffc0038e381c7000, 0x3ffff038e0705b,
      0x1f803f007fc71f80ad, 0x7fc0fc703f1f8f36, 0x7fff038fc7e07fc7, 0x1f8000ff8ff8fffff8 ]
  decide +kernel

theorem base4_18 : Plan 4 37 49 := by
  apply of_book
    [ 0x0, 0x9fa7e9fa7fb6, 0x163d8f63d8f6d, 0x7c1f07c1f0e3,
      0x186619866181f, 0xc9b26c9b2600, 0x1314c5314c5b6, 0x2e8ba2e8bb6d,
      0x1d2f4bd2f4ae3, 0x1ed7b5ed7b41f ]
  decide +kernel

theorem base4_21 : Plan 4 43 59 := by
  apply of_book
    [ 0x0, 0x7ffffff0007ff80, 0x7ff8000fff7c07e, 0x4007ff0ff0c3e79,
      0x3c0780f80fb31c7, 0x3f078c6080cdb4, 0x33ff6731f78820b, 0x4c0817bdc877ba8,
      0x7a0cd8423747456, 0x45f3a87d30f8e71, 0x37c39786cfbb19f, 0x83c6ffbff84fef ]
  decide +kernel

theorem base4_24 : Plan 4 49 69 := by
  apply of_book
    [ 0x0, 0x1fffc1ffff8004877f, 0x1fc03ffe007fe776d2, 0x3e3d81fe7e1ab98e,
      0x1021c279e1e1fd6939, 0xfde020619999a4e64, 0xfe1fc07e6066592cd, 0x101ffff81d18639532,
      0x1e79ae78064db, 0x1fffc19865679e2bae, 0x1fc03e607af87dff01, 0x3e3c1f879ffbd8fd,
      0x1021c2000000000000, 0xfde03ffff8004877f, 0xfe1fdfe007fe776d2, 0x101fff81fe7e1ab98e,
      0x79e1e1fd6939, 0x1fffc00619999a4e64, 0x1fc03e07e6066592cd, 0x3e3df81d18639532,
      0x1021c3e79ae78064db, 0xfde039865679e2bae, 0xfe1fc607af87dff01, 0x101ffe1f879ffbd8fd ]
  decide +kernel

theorem base4_27 : Plan 4 55 79 := by
  apply of_book
    [ 0x0, 0x7fff07fffe001fdffe00, 0x7f00fff801ff9c3f81fe, 0xf8f607f9f863f871f1,
      0x408709e78787f2066f8f, 0x3f78081866666dc18c6d, 0x3f87f01f98198e301a12, 0x407fffe0746191efe242,
      0x79e6b9e001f95bc, 0x7fff0661959e7fd863b9, 0x7f00f981ebe1fc267d67, 0xf8f07e1e7fe3e19edf,
      0x40870800000012000000, 0x3f780ffffe000ddffe00, 0x3f87f7f801ff8e3f81fe, 0x407ffe07f9f871f871f1,
      0x1e78787e0066f8f, 0x7fff001866667fc18c6d, 0x7f00f81f98199c301a12, 0xf8f7e0746183efe242,
      0x40870f9e6b9e121f95bc, 0x3f780e61959e6dd863b9, 0x3f87f181ebe1ee267d67, 0x407ff87e1e7ff1e19edf ]
  decide +kernel

theorem base4_30 : Plan 4 61 89 := by
  apply of_book
    [ 0x0, 0x1ffffffc7ff80001fdffe00, 0x1fffc003f007fff1c3f81fe, 0x3ffffe07fc0e3f871f1,
      0x1f803f0001ff03ff2066f8f, 0x7fc0fc01c0e38edc18c6d, 0x7fff038e381c70e301a12, 0x1f8000fff038e0711efe242,
      0x7fc71f8001f95bc, 0x1ffffffc703f1f8ffd863b9, 0x1fffc0038fc7e07fc267d67, 0x3fff8ff8fffe3e19edf,
      0x1f803f00000000012000000, 0x7fc0fc7ff80000ddffe00, 0x7fff03f007fff0e3f81fe, 0x1f8000fffe07fc0f1f871f1,
      0x1ff03fe0066f8f, 0x1ffffffc01c0e38ffc18c6d, 0x1fffc0038e381c71c301a12, 0x3ffff038e0703efe242,
      0x1f803f007fc71f8121f95bc, 0x7fc0fc703f1f8edd863b9, 0x7fff038fc7e07ee267d67, 0x1f8000ff8ff8ffff1e19edf ]
  decide +kernel

end Books
end InfoTheory.PaperProofs.HammingWeightFccExactRedundancy
end
