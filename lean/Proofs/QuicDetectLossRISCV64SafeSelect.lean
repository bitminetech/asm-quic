import Expected.QuicDetectLossRISCV64Checked
import Proofs.QuicPersistentCongestionRISCV64Equal
import Expected.QuicDetectLossRISCV64PCEnv
import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostRISCV64Baseline
import Expected.QuicDetectLossRISCV64CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64SafeSetup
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

theorem check_inspectTrace (e : Loaded l a) (valid : a.input.x.space ≤ 2) (atSlot : a.input.x.occupied[i]? = some item) :
    Fits .linuxRV (buffers a) (inspectTrace (buffers a) item) (12) := by
  exact ((check_slotPtrTrace e).cat
    ((check_advanceTrace e).cat
    ((check_infoTrace e valid atSlot).cat
    ((check_liveTestTrace e))))).raise (by decide)

theorem check_selectionTrace (e : Loaded l a) (valid : a.input.x.space ≤ 2) (atSlot : a.input.x.occupied[i]? = some item)
    (ack : Nat) (pkt : Packet) :
    Fits .linuxRV (buffers a) (selectionTrace (buffers a) item a.input.x.space ack pkt) (12) := by
  exact ((check_spaceTestTrace e).cat
    ((Fits.branch (pkt.space ≠ a.input.x.space) Fits.empty ((check_readNumberTrace e valid atSlot).cat
    ((check_numberTestTrace e).cat
    ((Fits.branch (ack < pkt.number) Fits.empty (check_readTimeTrace e valid atSlot)))))))).raise (by decide)

theorem check_decisionTrace (e : Loaded l a) (gap cutoff : Address) :
    Fits .linuxRV (buffers a) (decisionTrace (buffers a) gap cutoff) (16) := by
  exact ((check_gapTestTrace e).cat
    ((Fits.branch (3 ≤ gap.toNat) Fits.empty ((check_sentinelTestTrace e).cat
    ((Fits.branch (cutoff = unset) Fits.empty (check_ageTestTrace e))))))).raise (by decide)

theorem check_pendingTrace (e : Loaded l a) (stamp candidate current : Address) :
    Fits .linuxRV (buffers a) (pendingTrace (buffers a) (spacePtr a) stamp candidate current) (16) := by
  exact ((check_dueTrace e).cat
    ((Fits.branch (candidate.toNat < stamp.toNat) Fits.empty ((check_compareDeadlineTrace e).cat
    ((Fits.branch (current.toNat ≤ candidate.toNat) Fits.empty (check_writeDeadlineTrace e))))))).raise (by decide)

theorem check_liveSlotTrace (e : Loaded l a) (valid : a.input.x.space ≤ 2) (atSlot : a.input.x.occupied[i]? = some item)
    (ack : Nat) (pkt : Packet) :
    Fits .linuxRV (buffers a) (liveSlotTrace a i item ack pkt) (48) := by
  exact ((check_selectionTrace e valid atSlot ack pkt).cat
    ((Fits.branch (eligible a.input.x.space ack pkt) ((check_decisionTrace e (largest a - packetNumberW a.input item) (cutoffW a.input.x)).cat
    ((Fits.branch (clearSlot a.input.x pkt) Fits.empty (check_pendingTrace e (packetTimeW a.input item) (candidateW a.input item) (deadlineW a.input.x i))))) Fits.empty))).raise (by decide)

theorem check_lossFlagsTrace (e : Loaded l a) (i : Nat) (item : Expected.Slot) (pkt : Packet) :
    Fits .linuxRV (buffers a) (lossFlagsTrace a i item pkt) (16) := by
  exact ((check_flagShiftTrace e).cat
    (((check_flightBitTrace e).cat
    ((Fits.branch (pkt.inFlight = false) Fits.empty (check_updateLatestTrace e (packetTimeW a.input item) (latestLossW a.input.x i))))).cat
    ((check_elicitingBitTrace e)))).raise (by decide)

theorem check_chooseTrace (e : Loaded l a) (sw : Option SpanSweep) (bar : Address) :
    Fits .linuxRV (buffers a) (chooseTrace (buffers a) sw bar) (20) := by
  exact ((check_readEarliestTrace e).cat
    ((check_emptySpanTrace e).cat
    ((Fits.branch (earliestW sw = 0) (check_useCurrentTrace e) ((check_noBarrierTrace e).cat
    ((Fits.branch (bar = 0) Fits.empty ((check_readPreviousTrace e).cat
    ((check_sameEndpointTrace e).cat
    ((Fits.branch (bar = lastW sw) Fits.empty (check_useCurrentTrace e)))))))))))).raise (by decide)

theorem check_finishSpanTrace (e : Loaded l a) (st : SpanSweep) :
    Fits .linuxRV (buffers a) (finishSpanTrace (buffers a) st) (12) := by
  exact ((check_spanDiffTrace e).cat
    ((check_compareSpanTrace e).cat
    ((Fits.branch ((widthW st).toNat ≤ (bestW (some st)).toNat) Fits.empty (check_writeBestTrace e))))).raise (by decide)

end Quic.DetectLoss.Machine.RISCV64
