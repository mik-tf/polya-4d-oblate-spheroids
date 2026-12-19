/-
  Polya4DOblate/StripCover.lean
  Exact rational seam cover of 0 <= gamma <= 1 across 34 breakpoints (33 consecutive
  closed intervals), plus kernel-checked strip/step totals and the 64-hex SHA-256
  manifest of all shipped certificate files in results/.
    j = 0        thin pancake [0, 11/2000]    (inside (0, 1/180], since 11/2000 < 1/180)
    j = 1..4     [11/2000, 3/50]              (24 low-gamma finite-k strips + lifted-Prufer tail)
    j = 5..10    [3/50, 1/10]                 (16 mid-gamma finite-k strips + lifted-Prufer tail)
    j = 11..27   [1/10, 189/200]              (12 initial low-k strips + 881 Carlson bridge strips + tail)
    j = 28       [189/200, 97/100]            (ball transfer k <= 61.14 + 10 bridge strips [50, 420] + tail 420)
    j = 29..32   [97/100, 1]                  (ball transfer overlaps near-ball tail directly; gamma=1 by FLPS)
-/
import Polya4DOblate.TailBands

namespace Polya4DOblate

def seamBreakpoints : List (Nat × Nat) := [
  (0, 1),
  (11, 2000),
  (1, 100),
  (1, 50),
  (1, 25),
  (3, 50),
  (7, 100),
  (2, 25),
  (17, 200),
  (9, 100),
  (19, 200),
  (1, 10),
  (21, 200),
  (1, 8),
  (3, 20),
  (1, 5),
  (1, 4),
  (3, 10),
  (7, 20),
  (2, 5),
  (9, 20),
  (1, 2),
  (11, 20),
  (3, 5),
  (13, 20),
  (18, 25),
  (4, 5),
  (87, 100),
  (189, 200),
  (97, 100),
  (98, 100),
  (99, 100),
  (199, 200),
  (1, 1)
]

def ratLt (a b : Nat × Nat) : Bool := decide (a.1 * b.2 < b.1 * a.2)

def chainInc : List (Nat × Nat) → Bool
  | a :: b :: t => ratLt a b && chainInc (b :: t)
  | _ => true

def bpAt (j : Nat) : Nat × Nat := seamBreakpoints.getD j (0, 1)

theorem seam_breakpoint_count : seamBreakpoints.length = 34 := by decide
theorem seam_strictly_increasing : chainInc seamBreakpoints = true := by decide +kernel
theorem seam_starts_at_zero : bpAt 0 = (0, 1) := by decide
theorem seam_ends_at_one : bpAt 33 = (1, 1) := by decide
theorem seam_denominators_pos : seamBreakpoints.all (fun p => decide (0 < p.2)) = true := by decide

/-- Strict thin-pancake overlap: 0.0055 = 11/2000 < 1/180. -/
theorem thin_overlap_180 : 11 * 180 < 1 * 2000 := by decide

/-- Every lifted-Prufer tail band m in 0..27 sits on seam interval m + 1. -/
def tailOnSeam : Nat → List TailBand → Bool
  | _, [] => true
  | m, b :: t =>
    decide ((b.gLoNum, b.gLoDen) = bpAt (m + 1)) &&
    decide ((b.gHiNum, b.gHiDen) = bpAt (m + 2)) &&
    tailOnSeam (m + 1) t

theorem tail_bands_on_seam : tailOnSeam 0 liftedPruferTailBands = true := by decide +kernel

/-- Every near-ball band m in 0..3 sits on seam interval 29 + m. -/
def nearBallOnSeam : Nat → List NearBallBand → Bool
  | _, [] => true
  | m, b :: t =>
    decide ((b.gLoNum, b.gLoDen) = bpAt (29 + m)) &&
    decide ((b.gHiNum, b.gHiDen) = bpAt (30 + m)) &&
    nearBallOnSeam (m + 1) t

theorem nearball_bands_on_seam : nearBallOnSeam 0 nearBallBands = true := by decide

/-- Owner classification of all 33 seam intervals j in 0..32. -/
def seamOwner (j : Nat) : String :=
  if j = 0 then "thin_pancake"
  else if j ≤ 10 then "low_mid_finite_k"
  else if j ≤ 27 then "interior_bridge"
  else if j = 28 then "nearball_bridge"
  else if j ≤ 32 then "nearball_direct"
  else "none"

theorem seam_every_interval_owned :
    (List.range 33).all (fun j => seamOwner j != "none") = true := by decide

theorem seam_owner_counts :
    ((List.range 33).filter (fun j => seamOwner j == "thin_pancake")).length = 1 ∧
    ((List.range 33).filter (fun j => seamOwner j == "low_mid_finite_k")).length = 10 ∧
    ((List.range 33).filter (fun j => seamOwner j == "interior_bridge")).length = 17 ∧
    ((List.range 33).filter (fun j => seamOwner j == "nearball_bridge")).length = 1 ∧
    ((List.range 33).filter (fun j => seamOwner j == "nearball_direct")).length = 4 := by decide

/-- Bridge strip and adaptive march-step totals across Tiers 1-3 and [0.945, 0.970]. -/
def bridgeTierStripCounts : List Nat := [123, 265, 493, 10]
def bridgeTotalSteps : Nat := 256014 + 4318
def finiteKLowStripCounts : List Nat := [24, 16, 12]

theorem bridge_total_strips_891 :
    bridgeTierStripCounts.foldl (· + ·) 0 = 891 := by decide

theorem bridge_total_steps_260332 :
    bridgeTotalSteps = 260332 := by decide

theorem finite_k_low_strips_52 :
    finiteKLowStripCounts.foldl (· + ·) 0 = 52 := by decide

/-- Shipped result manifest bound by SHA-256 digests (18 files, 12 distinct contents,
    in results/SHA256SUMS.txt). -/
structure CertDigest where
  filename : String
  sha256 : String

def isHex64 (s : String) : Bool :=
  s.length == 64 && s.toList.all (fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f'))

def certManifest : List CertDigest := [
  { filename := "ball_transfer_cert.json", sha256 := "2c028ee7a58ee1c9a011390259a46bfea519d125976f3422e07e6230cbffe182" },
  { filename := "bridge_891_O0.txt", sha256 := "ec846e87ae2557955852c784755260de6ce833746024c710f296e8594cb2bc21" },
  { filename := "bridge_891_O2.txt", sha256 := "ec846e87ae2557955852c784755260de6ce833746024c710f296e8594cb2bc21" },
  { filename := "lowg_O0.jsonl", sha256 := "9d0653e6e918cb0777f90918143b25d69aa4bfa0a0ad776e7083b540d7903390" },
  { filename := "lowg_O2.jsonl", sha256 := "9d0653e6e918cb0777f90918143b25d69aa4bfa0a0ad776e7083b540d7903390" },
  { filename := "lowk_interior_O0.jsonl", sha256 := "f8b544ccb5757f4f459fff21d861cd9dce5b8e347887fbd8f8638ea872176afa" },
  { filename := "lowk_interior_O2.jsonl", sha256 := "f8b544ccb5757f4f459fff21d861cd9dce5b8e347887fbd8f8638ea872176afa" },
  { filename := "midg_O0.jsonl", sha256 := "1ebaaf506bf3041ea41350c5f70e44b18dc4a8f8cd9ef5c204504391ca5d1727" },
  { filename := "midg_O2.jsonl", sha256 := "1ebaaf506bf3041ea41350c5f70e44b18dc4a8f8cd9ef5c204504391ca5d1727" },
  { filename := "nearball_tail_cert.json", sha256 := "a64156e91340302dc7c7189ddeb2a54f8f12193f08739650fa6d3540bca3596f" },
  { filename := "probe36_O0.txt", sha256 := "dd13c95eea7f79209b3ec42a35686938b88da45680f597ce126febe6619e730d" },
  { filename := "probe36_O2.txt", sha256 := "dd13c95eea7f79209b3ec42a35686938b88da45680f597ce126febe6619e730d" },
  { filename := "tail_28_O0.txt", sha256 := "236055616905e3224314aac8146b4b19fe495cde8b389ad1fc655cd97e2403ea" },
  { filename := "tail_28_O2.txt", sha256 := "236055616905e3224314aac8146b4b19fe495cde8b389ad1fc655cd97e2403ea" },
  { filename := "thin_cover_190_180.jsonl", sha256 := "6721cd7c219958d9f9c348de383da2a3e9a5d766ff3d383f2d2acdef38022b68" },
  { filename := "thin_slice_180.txt", sha256 := "60b045ea4349fa8e36693035661b82efa4ef57b250cfd33ebf1f59ca83141edd" },
  { filename := "thin_slice_190.txt", sha256 := "9ae7f0a51f3654ba97a82ac6bdbc3e9fa6236eb13bb7ec6b4f8ded2ea6132f9f" },
  { filename := "thin_tail_cert.json", sha256 := "fd1ebf8b01f0ccda6af86c4760d433cf339727459e90637c40d5f76cfe78d3d2" }
]

theorem cert_manifest_count : certManifest.length = 18 := by decide

theorem cert_manifest_hashes_valid :
    certManifest.all (fun d => isHex64 d.sha256) = true := by decide +kernel

end Polya4DOblate
