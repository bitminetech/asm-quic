import Proofs.QuicSlotX86Integration
import Proofs.QuicCheckEventX86_64Return

namespace Quic.CheckEvent.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : Cpu} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.X86_64 (MemoryFrame)
open Quic.Lookup.X86_64 (header)


set_option linter.unusedSimpArgs false

open Quic.Vget.X86_64 (allOnes)

theorem store (h : Live c s) (pc : s.rip = atByte c.d.a.entry 236) {v : Address} (src : s.regs.rax = v) :
    ∃ t, Route c s [save c.d.a 236 c.d.a.output 8,ev c.d.a 239,ev c.d.a 241,load c.d.a 245 c.d.a.sp 8] t ∧
      Finished (model os) c t v := by
  let q := {s with mem := s.mem.writeSize .q c.d.a.output v,rip := s.rip+3}
  have kept : Kept c q := h.kept.trans (MemoryFrame.word _ _ _ (fun j hj =>
    .inl (member (r := c.d.a.result) (i := j) c.d.output hj)))
  have first : Route c s [save c.d.a 236 c.d.a.output 8] q := by
    refine tick (i := 69) (op := ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax),3⟩)
      (by decide) pc h.running h.kept rfl ?_ ?_ (fun _ _ bad => by cases bad) ?_
    · simp [observe,save,Ea.addr,Ea.offset,Regs.get,h.output,pc]
    · simp [X86.step,Cpu.stopped,h.running,Op.lockIllegal,wellFormed2,Operand.isMem,
        Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.writeMem,Cpu.setRip,Ea.addr,Ea.offset,
        Regs.get,Value.trunc,Size.mask,allOnes,h.output,src,q]
    · intro x n eq;cases eq;exact .inl ⟨rfl,rfl⟩
  have pq : q.rip = atByte c.d.a.entry 239 := by change s.rip+3 = _;rw [pc,atByte,BitVec.add_assoc];rfl
  let u := Vget.X86_64.cleared q
  have second : Route c q [ev c.d.a 239] u := by
    refine quiet (i := 70) (op := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩)
      (by decide) pq h.running kept rfl rfl ?_
    exact Vget.X86_64.clearRax _ h.running
  have ready : Returning c v u := by
    refine ⟨kept,h.running,h.sp,h.amb,?_,h.direction,rfl,Slot.X86_64.roundtrip_readSize_writeSize_q _ _ _⟩
    intro r hr
    apply Eq.trans _ (h.saved r hr)
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  obtain ⟨t,last,done⟩ := exitRun ready (by change q.rip+2 = _;rw [pq,atByte,BitVec.add_assoc];rfl)
  exact ⟨_,first.append (second.append last),done⟩

end Quic.CheckEvent.X86_64
