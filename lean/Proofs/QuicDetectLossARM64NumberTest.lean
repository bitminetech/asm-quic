import Proofs.QuicDetectLossARM64ReadTime
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64ReadNumber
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

open Quic.RangesRemove.ARM64 (compareFlags)
open Quic.StreamAdvance.ARM64 (hi_flag)

def numberTestTrace (p : Buffers) : List Event := [⟨p.entry+296,4,[]⟩,⟨p.entry+300,4,[]⟩]

theorem numberTest_run (e : Loaded l a) (valid : a.input.x.space ≤ 2)
    {pkt : Packet} (live : item.live = some pkt) {ack : Nat} (someAck : a.input.x.largestAcked = some ack)
    (h : Visiting a s i item 296) (info : reg s 9 = infoW a.input item) (pn : reg s 10 = packetNumberW a.input item) :
    ∃ t, Steps (buffers a).entry (numberTestTrace (buffers a)) s t ∧
      Visiting a t i item (if ack < pkt.number then 220 else 304) ∧ reg t 9 = infoW a.input item ∧
      reg t 10 = packetNumberW a.input item := by
  let p := buffers a
  have high : (largest a).toNat = ack := a.input.ackValue valid someAck
  have key := (a.input.packetValues valid h.atSlot live).2.1
  let u := (s.setPState (compareFlags (reg s 10) (reg s 25))).advancePC
  have image := h.toControl.image e
  have cmp : scalar s 74 = u := by
    change (program 0).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 10) (.gpr 25) .LSL 0) s = _
    simp [u,reg,HeapFree.ARM64.reg,Program.evalInst,execInstWithSvc,evalAddSub,
      shiftVal,shift64,State.readReg,State.writeReg,compareFlags,State.writeReg64]
  have pcu : u.pc = p.entry + 300 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have path : Steps p.entry (numberTestTrace p) s (scalar u 75) := by
    apply scalarStep (s := s) ⟨74,by decide⟩ image h.running h.pc trivial
    change Steps p.entry [observe p.entry 75 u] (scalar s 74) _
    rw [cmp]
    exact scalarStep (s := u) ⟨75,by decide⟩ image h.running pcu trivial (.stop _)
  have branch : scalar u 75 =
      if ack < pkt.number then u.setPC (u.pc+(-80)) else u.advancePC := by
    change (if ConditionHolds .HI u.pstate then u.setPC (u.pc+(-80)) else u.advancePC) = _
    have flags : u.pstate = compareFlags (reg s 10) (reg s 25) := rfl
    simp only [flags,hi_flag,pn,h.number,key,high,decide_eq_true_eq]
  rw [branch] at path
  by_cases newer : ack < pkt.number
  · rw [if_pos newer] at path ⊢
    have eq : u.setPC (u.pc+(-80)) =
        {s with pstate := u.pstate,pc := p.entry+220} := by
      unfold State.setPC
      rw [pcu,BitVec.add_assoc];rfl
    rw [eq] at path
    exact ⟨_,path,h.flags u.pstate _,info,pn⟩
  · rw [if_neg newer] at path ⊢
    have eq : u.advancePC =
        {s with pstate := u.pstate,pc := p.entry+304} := by
      unfold State.advancePC
      rw [pcu,BitVec.add_assoc];rfl
    rw [eq] at path
    exact ⟨_,path,h.flags u.pstate _,info,pn⟩

end Quic.DetectLoss.Machine.ARM64
