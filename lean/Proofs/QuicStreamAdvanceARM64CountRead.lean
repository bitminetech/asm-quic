import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceARM64Site
import Expected.QuicStreamAdvanceARM64Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveARM64Baseline


namespace Quic.StreamAdvance.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAdvance.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
set_option maxRecDepth 32000
set_option maxHeartbeats 4400000
set_option linter.unusedSimpArgs false


variable {os : OS} {a : Invocation os} {l d : Load os.profile} {s : State}

open Quic.HeapAlloc (Heap Write readLE)
open Quic.RangesAdd (Interval readWord)
open Quic.HeapFree.Registered (Access)
variable {p : Buffers} {t : State} {m : Bytes} {i : Nat}


theorem countRead (e : Loaded l a) (view : View (buffers a) (arena a s) m) :
    (s.mem.read8 (listPtr (buffers a) (streamKey a))).toNat =
      RangesRemove.count m (ranges (streamKey a)) := by
  rw [← view.count (tableFit a)]
  unfold RangesRemove.count arena stateBytes
  rw [← list_nat e.geometry (tableFit a)]
  rw [bytes_address]
  rfl

theorem countBranch (s : State) (v : BitVec 8) (h : reg s 10 = v.zeroExtend 64) :
    scalar s 7 = if v.toNat = 0 then s.setPC (s.pc + 56) else s.advancePC := by
  change (program 0).evalInst (.cbz .W32 false (.gpr 10) 56) s = _
  change s.readReg64 (.gpr 10) = _ at h
  have read : s.readReg32 (.gpr 10) = v.setWidth 32 := by
    change (s.readReg64 (.gpr 10)).setWidth 32 = _
    rw [h];simp
  have z : (s.readReg32 (.gpr 10)).setWidth 64 = 0 ↔ v.toNat = 0 := by
    rw [read,BitVec.toNat_eq,BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64),
      BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 32)]
    rfl
  simp [Program.evalInst,execInstWithSvc,State.readReg]
  split <;> rename_i test
  · exact (if_pos (z.mp test)).symm
  · exact (if_neg (mt z.mpr test)).symm

end Quic.StreamAdvance.ARM64
