import Expected.QuicDetectLossRISCV64Checked
import Proofs.QuicPersistentCongestionRISCV64Equal
import Expected.QuicDetectLossRISCV64PCEnv
import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostRISCV64Baseline
import Expected.QuicDetectLossRISCV64CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64SafeExit
import Proofs.QuicDetectLossGeometry

noncomputable section
namespace Quic.DetectLoss.Machine.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {d : Children l} {off : Nat}

variable {z : Deployment l a}

open Quic.HeapFree.Registered (Access)
variable {i : Nat} {item : Expected.Slot} {rows : List HistoryEntry} {row : HistoryEntry}

theorem check_startTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (startTrace (buffers a)) (28) := by
  exact ((check_firstTrace e).cat ((check_locateTrace e).cat ((check_gateTrace e)))).raise (by decide)

theorem check_rejectTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (rejectTrace (buffers a)) (48) := by
  exact ((check_startTrace e).cat ((check_rejectTraceHead e).cat ((check_returnTrace e)))).raise (by decide)

theorem check_successTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (successTrace (buffers a)) (20) := by
  exact ((check_successTraceHead e).cat ((check_returnTrace e))).raise (by decide)

theorem check_beforeSpace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (beforeSpace (buffers a)) (36) := by
  exact ((check_startTrace e).cat ((check_spaceSetup e).cat ((callSafe e .space)))).raise (by decide)

theorem check_afterSpace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (afterSpace a) (16) := by
  exact ((check_clearTrace e).cat ((check_readTrace e).cat ((check_checkTrace e)))).raise (by decide)

theorem check_quietTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (quietTrace (buffers a)) (28) := by
  exact ((check_skipCCTrace e).cat ((check_skipPCTrace e).cat ((check_successTrace e)))).raise (by decide)

theorem check_timingTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (timingTrace a) (40) := by
  exact ((check_measureTrace e).cat
    ((check_maximumTrace e).cat
    ((check_scaleTrace e).cat
    ((Fits.branch ((scaledW a.input.x).toNat < (maxW a.input.x).toNat) (check_saturatedTrace e) ((check_floorTrace e).cat
    ((check_cutoffTrace e)))))))).raise (by decide)

theorem check_toRing (e : Loaded l a) :
    Fits .linuxRV (buffers a) (toRing a) (80) := by
  exact ((check_afterSpace e).cat
    ((check_timingTrace e).cat
    ((check_initTrace e).cat
    ((check_sizeTrace e))))).raise (by decide)

theorem check_toScan (e : Loaded l a) (valid : a.input.x.space ≤ 2) (ne : a.input.x.occupied ≠ []) :
    Fits .linuxRV (buffers a) (toScan a) (100) := by
  exact ((check_toRing e).cat
    ((check_ringWordsTrace e).cat
    ((check_trailerAtTrace e).cat
    ((check_historyWordsTrace e valid ne).cat
    ((check_saveTrace e)))))).raise (by decide)

theorem check_ccSetup (e : Loaded l a) :
    Fits .linuxRV (buffers a) (ccSetup (buffers a)) (8) := by
  exact (((check_ccStageTrace e).cat ((check_ccLaunchTrace e))).cat ((callSafe e .congestion))).raise (by decide)

theorem check_pcSetup (e : Loaded l a) :
    Fits .linuxRV (buffers a) (pcSetup (buffers a)) (4) := by
  exact ((check_pcSetupHead e).cat ((callSafe e .persistent))).raise (by decide)

theorem check_retireSetup (e : Loaded l a) :
    Fits .linuxRV (buffers a) (retireSetup (buffers a)) (24) := by
  exact ((((check_offsetTrace e).cat
    ((check_requestTrace e))).cat
    ((check_retireLaunchTrace e))).cat
    ((callSafe e .retire))).raise (by decide)

theorem check_recordSetup (e : Loaded l a) :
    Fits .linuxRV (buffers a) (recordSetup (buffers a) (connection a)) (16) := by
  exact ((check_scanTestTrace e).cat
    ((check_stageIndexTrace e).cat
    ((check_recordLaunchTrace e).cat
    ((callSafe e .record))))).raise (by decide)

end Quic.DetectLoss.Machine.RISCV64
