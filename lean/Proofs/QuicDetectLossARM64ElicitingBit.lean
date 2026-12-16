import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64FlightBit
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


variable {i off : Nat} {item : Expected.Slot}

variable {q : List HistoryEntry × Option SpanSweep}

def elicitingBitTrace (p : Buffers) : List Event := [⟨p.entry+384,4,[]⟩,⟨p.entry+388,4,[]⟩]

theorem elicitingBit_run (e : Loaded l a) (valid : a.input.x.space ≤ 2)
    {pkt : Packet} (live : item.live = some pkt) (h : Tracking a s i item 384 q)
    (bits : reg s 12 = flagsW a.input item) (time : reg s 11 = packetTimeW a.input item) :
    ∃ t, Steps (buffers a).entry (elicitingBitTrace (buffers a)) s t ∧
      Tracking a t i item (if pkt.ackEliciting = false then 508 else 392) q ∧
      reg t 12 = flagsW a.input item ∧ reg t 11 = packetTimeW a.input item := by
  let p := buffers a
  have bit := (a.input.packetFlags valid h.atSlot live).2
  have zero : flagsW a.input item &&& 2 = 0 ↔ pkt.ackEliciting = false := by
    rw [← bit];simp [bne]
  let u : State := {s with pc := s.pc+4,pstate := (scalar s 96).pstate}
  have op : scalar s 96 = u := rfl
  have pcu : u.pc = p.entry+388 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have z : u.pstate.z = (reg s 12 &&& 2 == 0) := by
    change ((program 0).evalInst (.logicalImm .W64 .ANDS .xzr (.gpr 12) 2) s).pstate.z = _
    simp [Program.evalInst,execInstWithSvc,evalLogical,State.readReg,State.writeReg,
      State.readReg64,State.setPState,State.setPC,State.advancePC,reg,HeapFree.ARM64.reg]
  have branch : scalar u 97 =
      if pkt.ackEliciting = false then u.setPC (u.pc+120) else u.advancePC := by
    change (if u.pstate.z then u.setPC (u.pc+120) else u.advancePC) = _
    simp only [z,beq_iff_eq,bits,zero]
  have image := h.toControl.image e
  have path : Steps p.entry (elicitingBitTrace p) s (scalar u 97) := by
    apply scalarStep (s := s) ⟨96,by decide⟩ image h.running h.pc trivial
    change Steps p.entry [observe p.entry 97 u] (scalar s 96) _
    rw [op]
    exact scalarStep (s := u) ⟨97,by decide⟩ image h.running pcu trivial (.stop _)
  rw [branch] at path
  let next := if pkt.ackEliciting = false then 508 else 392
  let t : State := {s with pstate := u.pstate, pc := p.entry + BitVec.ofNat 64 next}
  have eq : (if pkt.ackEliciting = false then u.setPC (u.pc+120) else u.advancePC) = t := by
    unfold t next
    by_cases unused : pkt.ackEliciting = false
    · rw [if_pos unused,if_pos unused]
      unfold State.setPC
      rw [pcu,BitVec.add_assoc];rfl
    · rw [if_neg unused,if_neg unused]
      unfold State.advancePC
      rw [pcu,BitVec.add_assoc];rfl
  rw [eq] at path
  exact ⟨t,path,h.flags u.pstate next,bits,time⟩

end Quic.DetectLoss.Machine.ARM64
