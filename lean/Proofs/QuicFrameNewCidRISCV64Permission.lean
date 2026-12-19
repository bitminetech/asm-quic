import Proofs.QuicFrameStreamBudget
import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidRISCV64Budget

noncomputable section
namespace Quic.FrameNewCid.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open EthLib.Networking.Quic (Varint)

open Quic.Vget (relativeAddress)

open Quic.FrameStream.Registered (Small smallWidths nextTags nextPos)
set_option maxHeartbeats 6000000


theorem returnLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 16 (returnLog a.b) := by
  unfold returnLog
  exact ((publishLogSafe e).append (successLogSafe e)).mono (by decide)

theorem commitLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 24 (commitLog a.b) := by
  unfold commitLog
  exact (((saveFloorLogSafe e).append (acceptedLogSafe e)).append (returnLogSafe e)).mono (by decide)

theorem protocolLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 20 (protocolLog a.b) := by
  unfold protocolLog
  exact ((protocolErrorLogSafe e).append (returnLogSafe e)).mono (by decide)

theorem limitLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 20 (limitLog a.b) := by
  unfold limitLog
  exact ((limitErrorLogSafe e).append (returnLogSafe e)).mono (by decide)

theorem clearReturnLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 32 (clearReturnLog a.b) := by
  unfold clearReturnLog
  exact (((clearLogSafe e).append (afterClearLogSafe e)).append (commitLogSafe e)).mono (by decide)

theorem promoteLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 24 (promoteLog a.b) := by
  unfold promoteLog
  exact (((((((promote0LogSafe e).append (promote8LogSafe e)).append (promote16LogSafe e)).append (promote24LogSafe e)).append (promote32LogSafe e)).append (promote40LogSafe e)).append (promote48LogSafe e)).mono (by decide)

theorem takeSeqLogSafe (e : Loaded load a) (d : Controls) (h : Prefix) :
    Safe .linuxRV a.b 16 (takeSeqLog a.b d h) := by
  unfold takeSeqLog
  split
  · exact ((emptyForSeqLogSafe e).append ((retireSeqLogSafe e).append (skipToKeepLogSafe e))).mono (by decide)
  · split
    · exact ((emptyForSeqLogSafe e).append ((conflictSeqLogSafe e).append (Safe.nil (n := 0)))).mono (by decide)
    · exact ((emptyForSeqLogSafe e).append ((conflictSeqLogSafe e).append ((retireSeqLogSafe e).append (skipToKeepLogSafe e)))).mono (by decide)

theorem takeLiveLogSafe (e : Loaded load a) (d : Controls) (h : Prefix) :
    Safe .linuxRV a.b 16 (takeLiveLog a.b d h) := by
  unfold takeLiveLog
  split
  · exact ((emptyForLiveLogSafe e).append (retireLiveLogSafe e)).mono (by decide)
  · split
    · exact ((emptyForLiveLogSafe e).append ((conflictLiveLogSafe e).append (Safe.nil (n := 0)))).mono (by decide)
    · exact ((emptyForLiveLogSafe e).append ((conflictLiveLogSafe e).append (retireLiveLogSafe e))).mono (by decide)

theorem takeSpareLogSafe (e : Loaded load a) (d : Controls) (h : Prefix) :
    Safe .linuxRV a.b 16 (takeSpareLog a.b d h) := by
  unfold takeSpareLog
  split
  · exact ((emptyForSpareLogSafe e).append (retireSpareLogSafe e)).mono (by decide)
  · split
    · exact ((emptyForSpareLogSafe e).append ((conflictSpareLogSafe e).append (Safe.nil (n := 0)))).mono (by decide)
    · exact ((emptyForSpareLogSafe e).append ((conflictSpareLogSafe e).append (retireSpareLogSafe e))).mono (by decide)

theorem reuseLogSafe (e : Loaded load a) (d : Controls) (h : Prefix) :
    Safe .linuxRV a.b 16 (reuseLog a.b d h) := by
  unfold reuseLog
  split
  · exact ((duplicateLiveLogSafe e).append (Safe.nil (n := 0))).mono (by decide)
  · split
    · exact ((duplicateLiveLogSafe e).append ((duplicateSpareLogSafe e).append (Safe.nil (n := 0)))).mono (by decide)
    · split
      · exact ((duplicateLiveLogSafe e).append ((duplicateSpareLogSafe e).append ((emptySpareLogSafe e).append (Safe.nil (n := 0))))).mono (by decide)
      · exact ((duplicateLiveLogSafe e).append ((duplicateSpareLogSafe e).append ((emptySpareLogSafe e).append (skipToLimitLogSafe e)))).mono (by decide)

theorem liveLogSafe (e : Loaded load a) (d : Controls) (h : Prefix) :
    Safe .linuxRV a.b 24 (liveLog a.b d h) := by
  unfold liveLog
  split
  · exact ((testSpareLogSafe e).append (takeSpareLogSafe e d h)).mono (by decide)
  · exact ((testSpareLogSafe e).append (reuseLogSafe e d h)).mono (by decide)

theorem admitLogSafe (e : Loaded load a) (d : Controls) (h : Prefix) :
    Safe .linuxRV a.b 36 (admitLog a.b d h) := by
  unfold admitLog
  split
  · split
    · exact ((testLiveLogSafe e).append ((testBothLogSafe e).append (Safe.nil (n := 0)))).mono (by decide)
    · exact ((testLiveLogSafe e).append ((testBothLogSafe e).append (takeLiveLogSafe e d h))).mono (by decide)
  · exact ((testLiveLogSafe e).append (liveLogSafe e d h)).mono (by decide)

theorem sequenceLogSafe (e : Loaded load a) (d : Controls) (h : Prefix) :
    Safe .linuxRV a.b 40 (sequenceLog a.b d h) := by
  unfold sequenceLog
  split
  · exact ((testSeqLogSafe e).append (takeSeqLogSafe e d h)).mono (by decide)
  · exact ((testSeqLogSafe e).append (admitLogSafe e d h)).mono (by decide)

theorem selectFloorLogSafe (e : Loaded load a) (d : Controls) (h : Prefix) :
    Safe .linuxRV a.b 8 (selectFloorLog a.b d h) := by
  unfold selectFloorLog
  split
  · exact ((testFloorLogSafe e).append (Safe.nil (n := 0))).mono (by decide)
  · exact ((testFloorLogSafe e).append (raiseFloorLogSafe e)).mono (by decide)

theorem chooseLogSafe (e : Loaded load a) (d : Controls) (h : Prefix) :
    Safe .linuxRV a.b 68 (chooseLog a.b d h) := by
  unfold chooseLog
  split
  · exact (((loadCheckLengthLogSafe e).append (zeroCIDLogSafe e)).append (Safe.nil (n := 0))).mono (by decide)
  · exact (((loadCheckLengthLogSafe e).append (zeroCIDLogSafe e)).append ((((loadRetirementLogSafe e).append (selectFloorLogSafe e d h)).append (loadChoicesLogSafe e)).append (sequenceLogSafe e d h))).mono (by decide)

theorem installLogSafe (e : Loaded load a) (h : Prefix) (off : Nat)
    (fit : Fits h.seq h.prior h.cursor h.size a.b.stop) (ho : off+56 ≤ 2520) :
    Safe .linuxRV a.b 440 (installLog a.b h off) := by
  rcases fit with ⟨_,hi,_,sz,room⟩
  have id := idRunLogSafe e (h.cursor+1) (off+8) h.size (by omega) (by omega)
  have tok := tokenRunLogSafe e (h.cursor+1+h.size) (off+40) 16 (by omega) (by omega)
  exact ((((((padLogSafe e ho).append (idStartLogSafe e)).append id).append
    (tokenStartLogSafe e)).append tok).append (commitLogSafe e)).mono (by omega)

theorem fillLogSafe (e : Loaded load a) (h : Prefix)
    (fit : Fits h.seq h.prior h.cursor h.size a.b.stop) :
    Safe .linuxRV a.b 448 (fillLog a.b h) :=
  ((spareLogSafe e).append (installLogSafe e h 160 fit (by decide))).mono (by decide)

theorem currentChangeLogSafe (e : Loaded load a) (h : Prefix) (d : Controls) (fit : Fits h.seq h.prior h.cursor h.size a.b.stop) :
    Safe .linuxRV a.b 504 (currentChangeLog a.b h d) := by
  unfold currentChangeLog
  split
  · exact ((((activateLogSafe e).append (currentLogSafe e)).append (freshSlotLogSafe e)).append (installLogSafe e h 104 fit (by decide))).mono (by decide)
  · split
    · exact ((((activateLogSafe e).append (currentLogSafe e)).append (freshSlotLogSafe e)).append (((promoteLogSafe e).append (samePromotedLogSafe e)).append (clearReturnLogSafe e))).mono (by decide)
    · exact ((((activateLogSafe e).append (currentLogSafe e)).append (freshSlotLogSafe e)).append (((promoteLogSafe e).append (samePromotedLogSafe e)).append ((skipToFillLogSafe e).append (fillLogSafe e h fit)))).mono (by decide)

theorem spareChangeLogSafe (e : Loaded load a) (h : Prefix) (d : Controls) (fit : Fits h.seq h.prior h.cursor h.size a.b.stop) :
    Safe .linuxRV a.b 460 (spareChangeLog a.b h d) := by
  unfold spareChangeLog
  split
  · exact ((replaceSpareLogSafe e).append (clearReturnLogSafe e)).mono (by decide)
  · exact ((replaceSpareLogSafe e).append (fillLogSafe e h fit)).mono (by decide)

theorem handleLogSafe (e : Loaded load a) (h : Prefix) (d : Controls)
    (fit : Fits h.seq h.prior h.cursor h.size a.b.stop) :
    Safe .linuxRV a.b 572 (handleLog a.b h d) := by
  have act (i : Intent) : Safe .linuxRV a.b 504 (actionLog a.b h d i) := by
    cases i with
    | protocol => exact (protocolLogSafe e).mono (by decide)
    | limit => exact (limitLogSafe e).mono (by decide)
    | keep _ => exact (commitLogSafe e).mono (by decide)
    | removeCurrent => exact currentChangeLogSafe e h d fit
    | removeSpare => exact (spareChangeLogSafe e h d fit).mono (by decide)
    | fillSpare => exact (fillLogSafe e h fit).mono (by decide)
  exact (chooseLogSafe e d h).append (act _)

theorem bodyLogSafe (e : Loaded load a) (d : Controls) (k : Option Prefix) :
    Safe .linuxRV a.b 652 (bodyLog a.b d k) := by
  cases k with
  | none => exact Safe.nil
  | some h =>
    simp only [bodyLog,validateLog]
    have start := (locateLogSafe e).append (sequenceOrderLogSafe e)
    split
    · exact (start.append (Safe.nil (n := 0))).mono (by decide)
    split
    · exact (start.append ((lengthRoomLogSafe e).append (Safe.nil (n := 0)))).mono (by decide)
    have measured := (measureLogSafe e (i := h.cursor) (by omega)).append (testZeroLogSafe e)
    split
    · exact (start.append ((lengthRoomLogSafe e).append (measured.append (Safe.nil (n := 0))))).mono (by decide)
    split
    · exact (start.append ((lengthRoomLogSafe e).append (measured.append
        ((testLimitLogSafe e).append (Safe.nil (n := 0)))))).mono (by decide)
    split
    · exact (start.append ((lengthRoomLogSafe e).append (measured.append
        ((testLimitLogSafe e).append ((totalLogSafe e).append (Safe.nil (n := 0))))))).mono (by decide)
    have ok := handleLogSafe e h d (by unfold Fits; omega)
    exact (start.append ((lengthRoomLogSafe e).append (measured.append
      ((testLimitLogSafe e).append ((totalLogSafe e).append ((readyLogSafe e).append ok)))))).mono (by decide)

theorem wholeLogSafe (e : Loaded load a) (d : Controls) (k : Option Prefix) :
    Safe .linuxRV a.b 1024 (wholeLog a.b (selectors a.b (original a)) d k) := by
  have init := ((pushLogSafe e).append (unpackLogSafe e)).append (beginLogSafe e)
  have core := init.append (fieldsLogSafe e (bodyLogSafe e d k) _ (smallWidths 2 (wire a.b.args (view (original a) a.b.packet))))
  unfold wholeLog
  split
  · exact (core.append (Safe.nil (n := 0))).mono (by decide)
  · exact (core.append (invalidLogSafe e)).mono (by decide)

end Quic.FrameNewCid.RISCV64
