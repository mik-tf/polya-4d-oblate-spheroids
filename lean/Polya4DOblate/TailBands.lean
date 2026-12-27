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
  { gLoNum := 11, gLoDen := 2000, gHiNum := 1, gHiDen := 100, r0 := 190, nsub := 12, nu := 160, minMarginE6 := 24767, chkHex := "7da789efd2541290" },
  { gLoNum := 1, gLoDen := 100, gHiNum := 1, gHiDen := 50, r0 := 170, nsub := 12, nu := 160, minMarginE6 := 19079, chkHex := "903eec58b46d3ad3" },
  { gLoNum := 1, gLoDen := 50, gHiNum := 1, gHiDen := 25, r0 := 185, nsub := 12, nu := 160, minMarginE6 := 5196, chkHex := "ad06af575886563d" },
  { gLoNum := 1, gLoDen := 25, gHiNum := 3, gHiDen := 50, r0 := 210, nsub := 12, nu := 160, minMarginE6 := 1030, chkHex := "695aa26bcd9214f1" },
  { gLoNum := 3, gLoDen := 50, gHiNum := 7, gHiDen := 100, r0 := 235, nsub := 8, nu := 160, minMarginE6 := 2737, chkHex := "8f31f136665fd8eb" },
  { gLoNum := 7, gLoDen := 100, gHiNum := 2, gHiDen := 25, r0 := 255, nsub := 8, nu := 160, minMarginE6 := 918, chkHex := "873570c8e7bb7435" },
  { gLoNum := 2, gLoDen := 25, gHiNum := 17, gHiDen := 200, r0 := 265, nsub := 6, nu := 160, minMarginE6 := 608, chkHex := "5f97631a115df1ce" },
  { gLoNum := 17, gLoDen := 200, gHiNum := 9, gHiDen := 100, r0 := 280, nsub := 6, nu := 160, minMarginE6 := 1410, chkHex := "c1df12f612022721" },
  { gLoNum := 9, gLoDen := 100, gHiNum := 19, gHiDen := 200, r0 := 290, nsub := 6, nu := 160, minMarginE6 := 1412, chkHex := "7cf6bef1331930a4" },
  { gLoNum := 19, gLoDen := 200, gHiNum := 1, gHiDen := 10, r0 := 305, nsub := 6, nu := 160, minMarginE6 := 1038, chkHex := "ba9751cfccfff701" },
  { gLoNum := 1, gLoDen := 10, gHiNum := 21, gHiDen := 200, r0 := 320, nsub := 6, nu := 160, minMarginE6 := 653, chkHex := "80be9e0d91fadcc6" },
  { gLoNum := 21, gLoDen := 200, gHiNum := 1, gHiDen := 8, r0 := 395, nsub := 10, nu := 180, minMarginE6 := 1370, chkHex := "a7391e6a74df9e80" },
  { gLoNum := 1, gLoDen := 8, gHiNum := 3, gHiDen := 20, r0 := 455, nsub := 12, nu := 180, minMarginE6 := 197, chkHex := "94665188ab9de589" },
  { gLoNum := 3, gLoDen := 20, gHiNum := 1, gHiDen := 5, r0 := 590, nsub := 16, nu := 180, minMarginE6 := 74, chkHex := "b91f256a79630344" },
  { gLoNum := 1, gLoDen := 5, gHiNum := 1, gHiDen := 4, r0 := 655, nsub := 16, nu := 180, minMarginE6 := 97, chkHex := "159835ee211d62af" },
  { gLoNum := 1, gLoDen := 4, gHiNum := 3, gHiDen := 10, r0 := 675, nsub := 20, nu := 200, minMarginE6 := 142, chkHex := "00f7588fa91336e9" },
  { gLoNum := 3, gLoDen := 10, gHiNum := 7, gHiDen := 20, r0 := 700, nsub := 20, nu := 200, minMarginE6 := 171, chkHex := "c1ba89268af60c78" },
  { gLoNum := 7, gLoDen := 20, gHiNum := 2, gHiDen := 5, r0 := 705, nsub := 24, nu := 200, minMarginE6 := 40, chkHex := "71fd1d47dcde89a7" },
  { gLoNum := 2, gLoDen := 5, gHiNum := 9, gHiDen := 20, r0 := 720, nsub := 24, nu := 200, minMarginE6 := 116, chkHex := "06b3a51b28d88375" },
  { gLoNum := 9, gLoDen := 20, gHiNum := 1, gHiDen := 2, r0 := 720, nsub := 24, nu := 200, minMarginE6 := 147, chkHex := "0819b4406785c97a" },
  { gLoNum := 1, gLoDen := 2, gHiNum := 11, gHiDen := 20, r0 := 700, nsub := 24, nu := 200, minMarginE6 := 18, chkHex := "70d4840094842840" },
  { gLoNum := 11, gLoDen := 20, gHiNum := 3, gHiDen := 5, r0 := 670, nsub := 24, nu := 200, minMarginE6 := 27, chkHex := "2943a36e210c52e8" },
  { gLoNum := 3, gLoDen := 5, gHiNum := 13, gHiDen := 20, r0 := 635, nsub := 20, nu := 200, minMarginE6 := 22, chkHex := "ce613da6a05d38fe" },
  { gLoNum := 13, gLoDen := 20, gHiNum := 18, gHiDen := 25, r0 := 590, nsub := 20, nu := 180, minMarginE6 := 31, chkHex := "523dfb32de6b8129" },
  { gLoNum := 18, gLoDen := 25, gHiNum := 4, gHiDen := 5, r0 := 520, nsub := 20, nu := 180, minMarginE6 := 97, chkHex := "eb82edb28a5b96f2" },
  { gLoNum := 4, gLoDen := 5, gHiNum := 87, gHiDen := 100, r0 := 470, nsub := 16, nu := 180, minMarginE6 := 131, chkHex := "42790b52612c8b26" },
  { gLoNum := 87, gLoDen := 100, gHiNum := 189, gHiDen := 200, r0 := 420, nsub := 16, nu := 180, minMarginE6 := 32, chkHex := "d81127c61147888c" },
  { gLoNum := 189, gLoDen := 200, gHiNum := 97, gHiDen := 100, r0 := 420, nsub := 12, nu := 180, minMarginE6 := 5751, chkHex := "a8a2ae47b4c32ba2" }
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
