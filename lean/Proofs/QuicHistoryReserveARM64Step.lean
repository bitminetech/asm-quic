import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64Frame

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

theorem tick {i : Nat} {op : Instr} {e : Event} (hi : i < words.length)
    (pc : s.pc = address c.d.b.entry i) (live : s.status = .Running)
    (loaded : HasImage c.d.b.entry s.mem) (decoded : instruction i = op)
    (obs : observe s op = e) (safe : Safe c.d.b e)
    (exec : (program c.d.b.entry).evalInst op s = t) :
    Route c s [e] t := by
  subst t e op
  refine .one (i := ⟨i,hi⟩) pc live ?_ safe
  rw [pc]
  exact fetchAt loaded ⟨i,hi⟩

theorem advancePC {i j : Nat} (pc : s.pc = Offset c.d.b.entry i) (next : i+4 = j) :
    s.advancePC = s.setPC (Offset c.d.b.entry j) := by
  change s.setPC (s.pc+4) = _
  subst j
  rw [pc,Offset,Offset,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

theorem Route.cons {head : Event} {tail} (step : Route c s [head] u) (after : Route c u tail t) :
    Route c s (head::tail) t := .append step after


end Quic.HistoryReserve.ARM64
