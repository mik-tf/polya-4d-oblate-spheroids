/-
  Polya4DOblate/TailBands.lean
  All 28 unconditional lifted-Prufer all-k tail bands covering [11/2000, 97/100]
  and the 4 unconditional near-ball bands covering [97/100, 1], with exact rational
  endpoints, certified tail radii R0, positive margins (scaled by 10^6), and
  64-bit binary checksums (16 hex digits) from results/tail_28_O0.txt.
-/

namespace Polya4DOblate

structure TailBand where
  gLoNum : Nat
  gLoDen : Nat
  gHiNum : Nat
  gHiDen : Nat
  r0 : Nat
  nsub : Nat
  nu : Nat
  minMarginE6 : Nat
  chkHex : String

def isHex16 (s : String) : Bool :=
  s.length == 16 && s.toList.all (fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f'))

def TailBand.ok (b : TailBand) : Bool :=
  decide (0 < b.gLoDen) && decide (0 < b.gHiDen) &&
  decide (b.gLoNum * b.gHiDen < b.gHiNum * b.gLoDen) &&
  decide (0 < b.r0) && decide (b.r0 ≤ 720) &&
  decide (0 < b.minMarginE6) && isHex16 b.chkHex

def liftedPruferTailBands : List TailBand := [
  { gLoNum := 11, gLoDen := 2000, gHiNum := 1, gHiDen := 100, r0 := 190, nsub := 12, nu := 160, minMarginE6 := 24767, chkHex := "0d92a7a0141eaca2" },
  { gLoNum := 1, gLoDen := 100, gHiNum := 1, gHiDen := 50, r0 := 170, nsub := 12, nu := 160, minMarginE6 := 19079, chkHex := "f8eba2407f2cb0b0" },
  { gLoNum := 1, gLoDen := 50, gHiNum := 1, gHiDen := 25, r0 := 185, nsub := 12, nu := 160, minMarginE6 := 5196, chkHex := "eb7e0d4323bf3af5" },
  { gLoNum := 1, gLoDen := 25, gHiNum := 3, gHiDen := 50, r0 := 210, nsub := 12, nu := 160, minMarginE6 := 1030, chkHex := "cc7cb981aefc1469" },
  { gLoNum := 3, gLoDen := 50, gHiNum := 7, gHiDen := 100, r0 := 235, nsub := 8, nu := 160, minMarginE6 := 2737, chkHex := "66d9495be71c8d5e" },
  { gLoNum := 7, gLoDen := 100, gHiNum := 2, gHiDen := 25, r0 := 255, nsub := 8, nu := 160, minMarginE6 := 918, chkHex := "34a4381a6356a246" },
  { gLoNum := 2, gLoDen := 25, gHiNum := 17, gHiDen := 200, r0 := 265, nsub := 6, nu := 160, minMarginE6 := 608, chkHex := "cfb0a44d2c685527" },
  { gLoNum := 17, gLoDen := 200, gHiNum := 9, gHiDen := 100, r0 := 280, nsub := 6, nu := 160, minMarginE6 := 1410, chkHex := "d10009348d23360b" },
  { gLoNum := 9, gLoDen := 100, gHiNum := 19, gHiDen := 200, r0 := 290, nsub := 6, nu := 160, minMarginE6 := 1412, chkHex := "d4abf2bf932b9f40" },
  { gLoNum := 19, gLoDen := 200, gHiNum := 1, gHiDen := 10, r0 := 305, nsub := 6, nu := 160, minMarginE6 := 1038, chkHex := "772b2a64355083aa" },
  { gLoNum := 1, gLoDen := 10, gHiNum := 21, gHiDen := 200, r0 := 320, nsub := 6, nu := 160, minMarginE6 := 653, chkHex := "d016ebe5f0336528" },
  { gLoNum := 21, gLoDen := 200, gHiNum := 1, gHiDen := 8, r0 := 395, nsub := 10, nu := 180, minMarginE6 := 1370, chkHex := "f63eccbc8c7fb09a" },
  { gLoNum := 1, gLoDen := 8, gHiNum := 3, gHiDen := 20, r0 := 455, nsub := 12, nu := 180, minMarginE6 := 197, chkHex := "553a4467dc6e4970" },
  { gLoNum := 3, gLoDen := 20, gHiNum := 1, gHiDen := 5, r0 := 590, nsub := 16, nu := 180, minMarginE6 := 74, chkHex := "86d8ec6089beaae3" },
  { gLoNum := 1, gLoDen := 5, gHiNum := 1, gHiDen := 4, r0 := 655, nsub := 16, nu := 180, minMarginE6 := 97, chkHex := "c72c7805c963c314" },
  { gLoNum := 1, gLoDen := 4, gHiNum := 3, gHiDen := 10, r0 := 675, nsub := 20, nu := 200, minMarginE6 := 142, chkHex := "91aa5861eff117b7" },
  { gLoNum := 3, gLoDen := 10, gHiNum := 7, gHiDen := 20, r0 := 700, nsub := 20, nu := 200, minMarginE6 := 171, chkHex := "7f3add364617535c" },
  { gLoNum := 7, gLoDen := 20, gHiNum := 2, gHiDen := 5, r0 := 705, nsub := 24, nu := 200, minMarginE6 := 40, chkHex := "5dc9cc6da2a8e660" },
  { gLoNum := 2, gLoDen := 5, gHiNum := 9, gHiDen := 20, r0 := 720, nsub := 24, nu := 200, minMarginE6 := 116, chkHex := "3cc543a3002a4d63" },
  { gLoNum := 9, gLoDen := 20, gHiNum := 1, gHiDen := 2, r0 := 720, nsub := 24, nu := 200, minMarginE6 := 147, chkHex := "e0fd9b3f03eb5794" },
  { gLoNum := 1, gLoDen := 2, gHiNum := 11, gHiDen := 20, r0 := 700, nsub := 24, nu := 200, minMarginE6 := 18, chkHex := "290efd3156fd58fe" },
  { gLoNum := 11, gLoDen := 20, gHiNum := 3, gHiDen := 5, r0 := 670, nsub := 24, nu := 200, minMarginE6 := 27, chkHex := "12cac89207cc2853" },
  { gLoNum := 3, gLoDen := 5, gHiNum := 13, gHiDen := 20, r0 := 635, nsub := 20, nu := 200, minMarginE6 := 22, chkHex := "27753bee41e61d1f" },
  { gLoNum := 13, gLoDen := 20, gHiNum := 18, gHiDen := 25, r0 := 590, nsub := 20, nu := 180, minMarginE6 := 31, chkHex := "c47166ab9d66f38e" },
  { gLoNum := 18, gLoDen := 25, gHiNum := 4, gHiDen := 5, r0 := 520, nsub := 20, nu := 180, minMarginE6 := 97, chkHex := "0be731c571c9ee54" },
  { gLoNum := 4, gLoDen := 5, gHiNum := 87, gHiDen := 100, r0 := 470, nsub := 16, nu := 180, minMarginE6 := 131, chkHex := "07f7d31a54b4e1ff" },
  { gLoNum := 87, gLoDen := 100, gHiNum := 189, gHiDen := 200, r0 := 420, nsub := 16, nu := 180, minMarginE6 := 32, chkHex := "7b7c3cc9f66636f7" },
  { gLoNum := 189, gLoDen := 200, gHiNum := 97, gHiDen := 100, r0 := 420, nsub := 12, nu := 180, minMarginE6 := 5751, chkHex := "15165c547dd50f93" }
]

def bandsContiguous : List TailBand → Bool
  | a :: b :: t =>
    decide (a.gHiNum * b.gLoDen = b.gLoNum * a.gHiDen) && bandsContiguous (b :: t)
  | _ => true

theorem tail_bands_count : liftedPruferTailBands.length = 28 := by decide

theorem tail_bands_all_ok : liftedPruferTailBands.all TailBand.ok = true := by decide +kernel

theorem tail_bands_contiguous : bandsContiguous liftedPruferTailBands = true := by decide +kernel

theorem tail_bands_endpoints :
    (liftedPruferTailBands.head?.map (fun f => (f.gLoNum, f.gLoDen))) = some (11, 2000) ∧
    (liftedPruferTailBands.getLast?.map (fun l => (l.gHiNum, l.gHiDen))) = some (97, 100) := by
  decide

theorem tail_bands_max_r0 :
    (liftedPruferTailBands.map TailBand.r0).foldl Nat.max 0 = 720 := by decide

/-- Near-ball bands [97/100, 1] closed directly by ball transfer k_cov >= R0. -/
structure NearBallBand where
  gLoNum : Nat
  gLoDen : Nat
  gHiNum : Nat
  gHiDen : Nat
  r0E2 : Nat     -- tail start R0 scaled by 100
  kCovE2 : Nat   -- ball transfer floor k_cov(gLo) scaled by 100

def nearBallBands : List NearBallBand := [
  { gLoNum := 97, gLoDen := 100, gHiNum := 98, gHiDen := 100, r0E2 := 15600, kCovE2 := 15673 },
  { gLoNum := 98, gLoDen := 100, gHiNum := 99, gHiDen := 100, r0E2 := 22600, kCovE2 := 22657 },
  { gLoNum := 99, gLoDen := 100, gHiNum := 199, gHiDen := 200, r0E2 := 47300, kCovE2 := 47311 },
  { gLoNum := 199, gLoDen := 200, gHiNum := 1, gHiDen := 1, r0E2 := 92541, kCovE2 := 92541 }
]

def NearBallBand.ok (b : NearBallBand) : Bool :=
  decide (0 < b.gLoDen) && decide (0 < b.gHiDen) &&
  decide (b.gLoNum * b.gHiDen < b.gHiNum * b.gLoDen) &&
  decide (b.r0E2 ≤ b.kCovE2)

theorem nearball_bands_count : nearBallBands.length = 4 := by decide

theorem nearball_ball_transfer_overlap :
    nearBallBands.all NearBallBand.ok = true := by decide

end Polya4DOblate
