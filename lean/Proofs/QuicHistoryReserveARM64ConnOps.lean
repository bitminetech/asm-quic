import Proofs.QuicHistoryReserveConn
import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64Next

namespace Quic.HistoryReserve.ARM64
open Arm64 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : State}

theorem plusAt {j : Nat} {data : Bytes} {v : Address}
    (d b r : BitVec 5) (n : Nat) (h : At c data j s) (hj : j < words.length)
    (dec : instruction j = .addSubShift .W64 .ADD (.gpr d) (.gpr b) (.gpr r) .LSL n)
    (eq : reg s b + (reg s r <<< (n%64)) = v) (keep : reg (set s d v) 18 = reg s 18)
    (raw : (set s d v).regs.read 31 = s.regs.read 31 := by rfl) :
    Route c s [cpu c.d.key j none] (set s d v).advancePC ∧
    At c data (j+1) (set s d v).advancePC := by
  refine ⟨tick hj h.2 h.1.live h.1.permission.caller dec ?_ trivial ?_,
    ⟨h.1.view,h.1.permission,h.1.frame,h.1.live,h.1.sp,h.1.vectors,⟨keep.trans h.1.platform.1,raw.trans h.1.platform.2⟩⟩,?_⟩
  · change Event.caller s.pc none = _
    rw [h.2];rfl
  · subst v
    simp [set,reg,HeapAlloc.ARM64.reg,program,Program.evalInst,execInstWithSvc,evalAddSub,
      State.readReg,State.writeReg,addCarry,shiftVal,shift64]
  · change s.pc+4 = _
    rw [h.2,nextAddress]

end Quic.HistoryReserve.ARM64
