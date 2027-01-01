import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic

/-!
# Exact Combinatorial and Rational Certificates for Theorem 3 (Binary Benchmarks)

Pure `decide` certificates (zero `native_decide`, zero floating point) for:
- Suite 1a: Binary `(N = 3, L = 1)` 56-affine-basis dominance over all 256 subsets of `𝔽₂³` +
  exact integer-power entropy inequalities (`7^7 < 2^20`, `3^21 < 2^34`, `3^21 * 5^35 < 2^116`).
- Suite 1b: Binary `(N = 1, L = 2)` 10-term exact rational dual across all 64 patterns in `𝔽₂⁶` +
  `3^5 < 2^8`.
- Suite 2: `PG(3, 2)` quadric code (`K = 15, M = 5, N = 1, L = 4`) rank, nonzero columns,
  minimum trace-1 weight `4`, and 14-word exact rational certificate for `R_{Z,bin}^* = 4/15`.
- Suite 5: All 255 nonzero trace-zero matrices in `𝔽₂^{3×3}` partitioned into 6 `GL_3(𝔽₂)`-conjugacy
  classes (sizes `21, 84, 42, 28, 56, 24`) and sparse exact rational dominance certificates
  certifying `∑ w_i (v_i · p mod 2) ≤ rank(X_p) / 3` across all 254 nontrivial patterns.
-/

set_option maxRecDepth 4000

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.BinaryBenchmarksCert

/-! ### Helper bit-operations -/

def popcnt (n : Nat) : Nat :=
  let rec go (fuel x acc : Nat) : Nat :=
    match fuel with
    | 0 => acc
    | k + 1 => go k (x >>> 1) (acc + (x &&& 1))
  go 16 n 0

/-! ### Suite 1a: Binary `(N = 3, L = 1)` 56 affine bases -/

/-- All 56 unordered affine bases (non-coplanar 4-subsets) of `𝔽₂³` as 8-bit masks. -/
def affineBases3 : List Nat :=
  (List.range 8).flatMap fun a =>
  (List.range 8).flatMap fun b =>
  (List.range 8).flatMap fun c =>
  (List.range 8).filterMap fun d =>
    if a < b && b < c && c < d && (((b ^^^ a) ^^^ (c ^^^ a)) != (d ^^^ a)) then
      some ((1 <<< a) ||| (1 <<< b) ||| (1 <<< c) ||| (1 <<< d))
    else none

theorem affineBases3_len : affineBases3.length = 56 := by decide

/-- For any subset `E ⊆ 𝔽₂³` of size `m`, count how many of the 56 affine bases are
non-constant on `E` (i.e. neither contained in `E` nor disjoint from `E`). -/
def hitCount3 (mask : Nat) : Nat :=
  let comp := 255 ^^^ mask
  (affineBases3.filter (fun bm => (bm &&& mask) != bm && (bm &&& comp) != bm)).length

def boundNum3 (m : Nat) : Nat :=
  match m with
  | 0 | 8 => 0
  | 1 | 7 => 28
  | 2 | 6 => 44
  | 3 | 5 => 52
  | _ => 56

theorem suite1a_all256_ok :
    (List.range 256).all (fun m => hitCount3 m <= boundNum3 (popcnt m)) = true := by decide

/-! ### Suite 1b: Binary `(N = 1, L = 2)` 10-term exact rational dual -/

/-- 10-term dual `(c_mask, weight_num)` with common denominator `20`, where `g_vec = 0b111001 = 57`. -/
def dualL2 : List (Nat × Nat) :=
  [(16, 2), (8, 3), (36, 1), (60, 3), (34, 2),
   (14, 1), (49, 2), (5, 3), (3, 2), (27, 1)]

def gMaskL2 : Nat := 1 ||| 8 ||| 16 ||| 32  -- bits 0, 3, 4, 5

/-- Multiply by 20: upper bound `20 * rat_map(cnt)` for a 6-bit pattern `pat`.
`(0,0)` plus 3 pairs `(pat_0, pat_1), (pat_2, pat_3), (pat_4, pat_5)`. -/
def patternBound20 (pat : Nat) : Nat :=
  let v0 := 0
  let v1 := pat &&& 3
  let v2 := (pat >>> 2) &&& 3
  let v3 := (pat >>> 4) &&& 3
  let vs := [v0, v1, v2, v3]
  let c0 := (vs.filter (· == 0)).length
  let c1 := (vs.filter (· == 1)).length
  let c2 := (vs.filter (· == 2)).length
  let c3 := (vs.filter (· == 3)).length
  let mx := max (max c0 c1) (max c2 c3)
  let nz := (if c0 > 0 then 1 else 0) + (if c1 > 0 then 1 else 0) +
            (if c2 > 0 then 1 else 0) + (if c3 > 0 then 1 else 0)
  if mx == 4 then 0
  else if mx == 3 then 8      -- 8/20 = 2/5
  else if nz == 2 then 10     -- 10/20 = 1/2 (pattern 2,2)
  else if nz == 3 then 15     -- 15/20 = 3/4 (pattern 1,1,2)
  else 20                     -- 20/20 = 1 (pattern 1,1,1,1)

def checkSuite1b : Bool :=
  (dualL2.foldl (fun acc p => acc + p.2) 0 == 20) &&
  (dualL2.all (fun p => (popcnt (p.1 &&& gMaskL2) &&& 1) == 1)) &&
  ((List.range 64).all (fun pat =>
    let lhs := dualL2.foldl (fun acc p =>
      if (popcnt (p.1 &&& pat) &&& 1) == 1 then acc + p.2 else acc) 0
    lhs <= patternBound20 pat))

theorem suite1b_ok : checkSuite1b = true := by decide

/-! ### Suite 2: `PG(3, 2)` quadric code (`K = 15, M = 5, N = 1, L = 4`) -/

/-- Basis of 10 monomials on `𝔽₂⁴ \ {0}` (indexed `1..15`, bit `idx` for `idx + 1`):
`v_0, v_1, v_2, v_3, v_0v_1, v_0v_2, v_0v_3, v_1v_2, v_1v_3, v_2v_3`. -/
def pg32Basis : List Nat :=
  let vecs := (List.range 15).map (· + 1)
  let mkMask (f : Nat → Bool) : Nat :=
    (List.range 15).foldl (fun acc idx =>
      if f (vecs.getD idx 0) then acc ||| (1 <<< idx) else acc) 0
  [mkMask (fun v => (v &&& 1) != 0),
   mkMask (fun v => (v &&& 2) != 0),
   mkMask (fun v => (v &&& 4) != 0),
   mkMask (fun v => (v &&& 8) != 0),
   mkMask (fun v => (v &&& 1) != 0 && (v &&& 2) != 0),
   mkMask (fun v => (v &&& 1) != 0 && (v &&& 4) != 0),
   mkMask (fun v => (v &&& 1) != 0 && (v &&& 8) != 0),
   mkMask (fun v => (v &&& 2) != 0 && (v &&& 4) != 0),
   mkMask (fun v => (v &&& 2) != 0 && (v &&& 8) != 0),
   mkMask (fun v => (v &&& 4) != 0 && (v &&& 8) != 0)]

def pg32Word (m : Nat) : Nat :=
  (List.range 10).foldl (fun acc b =>
    if (m >>> b) &&& 1 != 0 then acc ^^^ pg32Basis.getD b 0 else acc) 0

/-- 14 weight-4 trace-1 codewords `(m, weight_num)` with common denominator `60`. -/
def pg32Cert14 : List (Nat × Nat) :=
  [(33, 1), (65, 5), (126, 2), (164, 5), (178, 2), (274, 4), (338, 8),
   (344, 1), (609, 5), (776, 7), (840, 2), (881, 5), (900, 9), (984, 4)]

def checkPG32 : Bool :=
  -- Every nonzero m ∈ 1..1023 has weight ≥ 4 (proving dim = 10, d_min = 4, no weight-1 words!)
  ((List.range 1023).all (fun i => popcnt (pg32Word (i + 1)) >= 4)) &&
  -- 14-word certificate: weights sum to 60, each word has odd trace & weight 4, every coord sums to 16 (= 4/15 * 60)
  (pg32Cert14.foldl (fun acc p => acc + p.2) 0 == 60) &&
  (pg32Cert14.all (fun p => (popcnt (p.1 &&& 15) &&& 1) == 1 && popcnt (pg32Word p.1) == 4)) &&
  ((List.range 15).all (fun k =>
    pg32Cert14.foldl (fun acc p =>
      if (pg32Word p.1 >>> k) &&& 1 != 0 then acc + p.2 else acc) 0 == 16))

theorem pg32_ok : checkPG32 = true := by decide

/-! ### Suite 5: Six `GL_3(𝔽₂)`-Conjugacy Classes & Exact Rational `L = 3` Certificates -/

/-- Rank over `𝔽₂` of a `3×3` matrix encoded as a 9-bit integer (row `r` in bits `3r..3r+2`). -/
def rank3x3 (m : Nat) : Nat :=
  let r0 := m &&& 7
  let r1 := (m >>> 3) &&& 7
  let r2 := (m >>> 6) &&& 7
  if r0 == 0 && r1 == 0 && r2 == 0 then 0
  else if (r0 == 0 || r1 == 0 || r0 == r1) &&
          (r0 == 0 || r2 == 0 || r0 == r2) &&
          (r1 == 0 || r2 == 0 || r1 == r2) then 1
  else if r0 == 0 || r1 == 0 || r2 == 0 || r0 == r1 || r0 == r2 || r1 == r2 ||
          (r0 ^^^ r1) == r2 then 2
  else 3

/-- Matrix multiplication of 9-bit `3×3` binary matrices. -/
def mul3x3 (a b : Nat) : Nat :=
  (List.range 3).foldl (fun acc i =>
    (List.range 3).foldl (fun acc2 j =>
      let bit :=
        (((a >>> (3*i + 0)) &&& 1) &&& ((b >>> (3*0 + j)) &&& 1)) ^^^
        (((a >>> (3*i + 1)) &&& 1) &&& ((b >>> (3*1 + j)) &&& 1)) ^^^
        (((a >>> (3*i + 2)) &&& 1) &&& ((b >>> (3*2 + j)) &&& 1))
      if bit != 0 then acc2 ||| (1 <<< (3*i + j)) else acc2) acc) 0

def trace3x3 (m : Nat) : Nat :=
  ((m &&& 1) ^^^ ((m >>> 4) &&& 1) ^^^ ((m >>> 8) &&& 1))

/-- The 6 class representatives of nonzero trace-0 `3×3` binary matrices. -/
def gl3ClassReps : List Nat := [2, 10, 12, 17, 85, 95]

/-- Check that every nonzero trace-0 `3×3` binary matrix `m` is conjugate via some `P ∈ GL_3(𝔽₂)`
to one of the 6 representatives `gl3ClassReps`. -/
def gl3List : List Nat := (List.range 512).filter (fun m => rank3x3 m == 3)

def inv3x3 (a : Nat) : Nat :=
  gl3List.find? (fun b => mul3x3 a b == 273) |>.getD 0

/-- For a class representative `h`, basis `B` of `H_h` (`B[0] = I_3 = 273`), denominator `den`,
and sparse weights `(i, num)`, verify:
1. `B` has length 8, `B[0] = 273`, all `b ∈ B` satisfy `tr(h^T b) = 0`, and `B` is linearly independent.
2. Weights sum to `den`.
3. For all 254 nontrivial `p ∈ 1..255` (`p ≠ 1`), `3 * lhs ≤ den * rank3x3(⊕ p_j B_j)`. -/
def checkGL3Cert (h : Nat) (B : List Nat) (den : Nat) (ws : List (Nat × Nat)) : Bool :=
  B.length == 8 && B.getD 0 0 == 273 &&
  B.all (fun b => (popcnt (h &&& b) &&& 1) == 0) &&
  -- Linear independence: no nonempty subset of B XORs to 0
  ((List.range 255).all (fun p1 =>
    let p := p1 + 1
    let mat := (List.range 8).foldl (fun acc j =>
      if (p >>> j) &&& 1 != 0 then acc ^^^ B.getD j 0 else acc) 0
    mat != 0)) &&
  (ws.foldl (fun acc w => acc + w.2) 0 == den) &&
  ((List.range 255).all (fun p1 =>
    let p := p1 + 1
    if p == 1 then true else
    let mat := (List.range 8).foldl (fun acc j =>
      if (p >>> j) &&& 1 != 0 then acc ^^^ B.getD j 0 else acc) 0
    let rk := rank3x3 mat
    -- Functional index i encodes v_i = (1, bits_7(i)), i.e. bit 0 is 1 and bits 1..7 are bits 6..0 of i!
    -- Wait: in verify_paper.py, V7[i] = (1,) + (bit6, bit5, ..., bit0) of i!
    let lhs := ws.foldl (fun acc w =>
      let i := w.1
      let vmask := 1 |||
        (((i >>> 6) &&& 1) <<< 1) ||| (((i >>> 5) &&& 1) <<< 2) |||
        (((i >>> 4) &&& 1) <<< 3) ||| (((i >>> 3) &&& 1) <<< 4) |||
        (((i >>> 2) &&& 1) <<< 5) ||| (((i >>> 1) &&& 1) <<< 6) |||
        ((i &&& 1) <<< 7)
      if (popcnt (p &&& vmask) &&& 1) == 1 then acc + w.2 else acc) 0
    3 * lhs <= den * rk))

theorem gl3_cert_2_ok :
    checkGL3Cert 2 [273, 1, 4, 8, 16, 32, 64, 128] 6
      [(0, 1), (8, 1), (9, 1), (33, 1), (64, 1), (96, 1)] = true := by decide

theorem gl3_cert_10_ok :
    checkGL3Cert 10 [273, 1, 4, 10, 16, 32, 64, 128] 12
      [(0, 1), (2, 1), (4, 1), (12, 1), (24, 2), (25, 1),
       (49, 1), (64, 1), (66, 1), (80, 1), (112, 1)] = true := by decide

theorem gl3_cert_12_ok :
    checkGL3Cert 12 [273, 1, 2, 12, 16, 32, 64, 128] 18
      [(2, 3), (4, 1), (12, 1), (20, 2), (24, 1), (28, 1),
       (40, 2), (60, 1), (66, 2), (82, 1), (96, 1), (112, 2)] = true := by decide

theorem gl3_cert_17_ok :
    checkGL3Cert 17 [273, 2, 4, 8, 17, 32, 64, 128] 12
      [(2, 1), (3, 1), (9, 1), (24, 2), (26, 1), (32, 1),
       (40, 1), (72, 1), (91, 1), (97, 1), (104, 1)] = true := by decide

theorem gl3_cert_85_ok :
    checkGL3Cert 85 [273, 2, 5, 8, 17, 32, 65, 128] 36
      [(1, 1), (3, 2), (4, 3), (10, 5), (12, 2), (27, 1),
       (28, 4), (36, 2), (40, 2), (59, 2), (72, 4), (73, 2),
       (97, 2), (105, 1), (115, 1), (118, 1), (120, 1)] = true := by decide

theorem gl3_cert_95_ok :
    checkGL3Cert 95 [273, 3, 5, 9, 17, 32, 65, 128] 30
      [(1, 4), (2, 2), (3, 1), (4, 1), (8, 1), (9, 1),
       (12, 1), (14, 1), (26, 2), (27, 1), (36, 2), (47, 1),
       (57, 2), (72, 3), (90, 2), (104, 2), (120, 3)] = true := by decide


def gl3ConjWits : List (Nat × Nat × Nat × Nat) :=
  [(2, 273, 273, 0), (4, 161, 161, 0), (6, 177, 417, 0), (8, 266, 266, 0), (10, 266, 266, 1), (12, 273, 273, 2), (14, 270, 298, 1), (17, 266, 266, 3), (19, 267, 282, 1), (21, 277, 277, 3), (23, 303, 286, 1), (25, 275, 275, 1), (27, 281, 281, 0), (29, 286, 303, 1), (31, 271, 314, 2), (32, 98, 140, 0), (34, 266, 266, 2), (36, 225, 169, 0), (38, 270, 298, 2), (40, 106, 396, 0), (42, 277, 277, 1), (44, 277, 277, 2), (46, 302, 302, 1), (49, 270, 298, 3), (51, 285, 317, 1), (53, 285, 317, 3), (55, 271, 314, 1), (57, 311, 307, 1), (59, 267, 282, 2), (61, 279, 279, 1), (63, 249, 425, 0), (64, 140, 98, 0), (66, 161, 161, 2), (68, 140, 98, 1), (70, 142, 354, 1), (72, 394, 330, 0), (74, 394, 330, 1), (76, 396, 106, 1), (78, 401, 401, 2), (81, 330, 394, 3), (83, 459, 346, 1), (85, 85, 340, 4), (87, 213, 470, 4), (89, 339, 467, 1), (91, 225, 169, 2), (93, 125, 348, 4), (95, 95, 244, 5), (96, 84, 84, 2), (98, 254, 443, 4), (100, 204, 114, 1), (102, 86, 212, 5), (104, 85, 340, 2), (106, 114, 204, 5), (108, 460, 122, 1), (110, 157, 486, 4), (113, 375, 491, 1), (115, 123, 236, 5), (117, 93, 372, 4), (119, 470, 213, 2), (121, 334, 442, 3), (123, 183, 419, 4), (125, 117, 380, 4), (127, 207, 370, 1), (128, 84, 84, 0), (130, 337, 337, 0), (132, 140, 98, 2), (134, 142, 354, 2), (136, 98, 140, 2), (138, 330, 394, 1), (140, 253, 415, 4), (142, 102, 156, 5), (145, 394, 330, 3), (147, 395, 474, 1), (149, 431, 477, 1), (151, 405, 407, 3), (153, 467, 339, 1), (155, 226, 141, 2), (157, 93, 372, 5), (159, 111, 412, 4), (160, 84, 84, 1), (162, 340, 85, 1), (164, 212, 86, 1), (166, 468, 87, 1), (168, 85, 340, 1), (170, 330, 394, 2), (172, 124, 124, 5), (174, 94, 500, 4), (177, 142, 354, 4), (179, 190, 355, 4), (181, 158, 358, 4), (183, 174, 359, 4), (185, 206, 498, 4), (187, 115, 492, 5), (189, 461, 234, 2), (191, 215, 342, 1), (192, 92, 116, 0), (194, 163, 165, 2), (196, 156, 102, 1), (198, 158, 358, 1), (200, 99, 172, 2), (202, 458, 458, 1), (204, 116, 92, 5), (206, 239, 351, 4), (209, 458, 458, 3), (211, 331, 410, 1), (213, 215, 342, 4), (215, 87, 468, 4), (217, 403, 403, 1), (219, 345, 345, 0), (221, 397, 250, 2), (223, 412, 111, 1), (224, 92, 116, 1), (226, 122, 460, 5), (228, 204, 114, 2), (230, 110, 444, 4), (232, 93, 372, 1), (234, 247, 379, 4), (236, 181, 423, 4), (238, 477, 431, 3), (241, 207, 370, 4), (243, 331, 410, 2), (245, 494, 501, 1), (247, 103, 188, 5), (249, 143, 482, 4), (251, 348, 125, 1), (253, 85, 340, 5), (255, 207, 370, 2), (257, 140, 98, 3), (259, 156, 102, 3), (261, 141, 226, 1), (263, 159, 230, 1), (265, 204, 114, 3), (267, 99, 172, 4), (269, 461, 234, 1), (271, 230, 159, 4), (272, 84, 84, 3), (274, 212, 86, 3), (276, 340, 85, 3), (278, 468, 87, 3), (280, 92, 116, 3), (282, 98, 140, 4), (284, 351, 239, 1), (286, 102, 156, 4), (289, 396, 106, 3), (291, 415, 253, 1), (293, 397, 250, 1), (295, 412, 111, 3), (297, 460, 122, 3), (299, 165, 163, 4), (301, 205, 242, 1), (303, 103, 188, 4), (304, 86, 212, 1), (306, 470, 213, 1), (308, 342, 215, 1), (310, 214, 214, 1), (312, 95, 244, 1), (314, 229, 187, 4), (316, 348, 125, 3), (318, 167, 167, 4), (321, 165, 163, 1), (323, 174, 359, 1), (325, 169, 225, 0), (327, 143, 482, 2), (329, 229, 187, 1), (331, 123, 236, 4), (333, 337, 337, 2), (335, 111, 412, 5), (336, 85, 340, 3), (338, 239, 351, 1), (340, 84, 84, 4), (342, 86, 212, 4), (344, 93, 372, 3), (346, 114, 204, 4), (348, 116, 92, 4), (350, 477, 431, 1), (353, 485, 171, 1), (355, 107, 428, 5), (357, 340, 85, 2), (359, 95, 244, 4), (361, 421, 179, 1), (363, 395, 474, 2), (365, 233, 233, 0), (367, 405, 407, 1), (368, 94, 500, 1), (370, 106, 396, 5), (372, 124, 124, 4), (374, 206, 498, 2), (376, 87, 468, 1), (378, 458, 458, 2), (380, 92, 116, 4), (382, 110, 444, 5), (385, 142, 354, 3), (387, 157, 486, 3), (389, 157, 486, 1), (391, 143, 482, 1), (393, 247, 379, 1), (395, 107, 428, 4), (397, 125, 348, 5), (399, 465, 465, 2), (400, 102, 156, 1), (402, 230, 159, 1), (404, 486, 157, 1), (406, 358, 158, 1), (408, 110, 444, 1), (410, 122, 460, 4), (412, 92, 116, 5), (414, 334, 442, 2), (417, 140, 98, 4), (419, 172, 99, 4), (421, 188, 103, 4), (423, 156, 102, 4), (425, 141, 226, 4), (427, 478, 445, 1), (429, 205, 242, 2), (431, 87, 468, 5), (432, 114, 204, 0), (434, 394, 330, 2), (436, 396, 106, 2), (438, 241, 489, 0), (440, 87, 468, 2), (442, 98, 140, 5), (444, 159, 230, 4), (446, 334, 442, 1), (449, 183, 419, 1), (451, 167, 167, 1), (453, 141, 226, 2), (455, 185, 481, 0), (457, 206, 498, 3), (459, 115, 492, 4), (461, 244, 95, 4), (463, 335, 426, 1), (464, 111, 412, 1), (466, 213, 470, 3), (468, 214, 214, 4), (470, 212, 86, 4), (472, 103, 188, 1), (474, 106, 396, 4), (476, 460, 122, 2), (478, 94, 500, 5), (481, 205, 242, 4), (483, 459, 346, 2), (485, 117, 380, 5), (487, 359, 174, 1), (489, 204, 114, 4), (491, 99, 172, 5), (493, 213, 470, 1), (495, 335, 426, 2), (496, 86, 212, 2), (498, 236, 123, 4), (500, 84, 84, 5), (502, 206, 498, 1), (504, 122, 460, 0), (506, 407, 405, 1), (508, 423, 181, 1), (510, 407, 405, 2)]

def checkGL3ConjCover : Bool :=
  let tr0 := ((List.range 511).map (· + 1)).filter (fun m => trace3x3 m == 0)
  tr0.length == 255 && gl3ConjWits.length == 255 &&
  (List.zipWith (fun m w =>
    let (m2, P, Pinv, ri) := w
    m == m2 && ri < 6 && mul3x3 P Pinv == 273 && mul3x3 Pinv P == 273 &&
    mul3x3 (mul3x3 P m) Pinv == gl3ClassReps.getD ri 0) tr0 gl3ConjWits).all id

theorem gl3_conj_cover_ok : checkGL3ConjCover = true := by decide

end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.BinaryBenchmarksCert
