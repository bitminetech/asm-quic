import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceARM64Retire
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

theorem seen_effect (s : State) :
    scalar s 42 = if (reg s 10).getLsbD 63 = true then s.advancePC else s.setPC (s.pc+32) := by
  change (program 0).evalInst (.tbz .W64 false (.gpr 10) 63 32) s = _
  simp [Program.evalInst,execInstWithSvc,State.readReg,reg,Quic.HeapFree.ARM64.reg]
  cases (s.readReg64 (.gpr 10#5))[63] <;> rfl

theorem below_effect (s : State) {x y : Address}
    (h : s.pstate = Quic.RangesRemove.ARM64.compareFlags x y) :
    scalar s 46 = if x.toNat < y.toNat then s.setPC (s.pc+16) else s.advancePC := by
  change (program 0).evalInst (.bCond .CC 16) s = _
  simp [Program.evalInst,execInstWithSvc,ConditionHolds,h,Quic.RangesRemove.ARM64.compareCarry]

end Quic.StreamAdvance.ARM64
