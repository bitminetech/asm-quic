import Proofs.QuicCheckEventX86_64Jump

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

theorem exitbad (h : At c (.last .bad) s) :
    ∃ t, Route c s ((blocks c.d.a).last .bad) t ∧ Finished (model os) c t 0 := by
  have pc : s.rip = atByte c.d.a.entry 234 := h.pc
  let q := Vget.X86_64.cleared s
  have first : Route c s [ev c.d.a 234] q := by
    refine quiet (i := 68) (op := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩)
      (by decide) pc h.running h.kept rfl rfl ?_
    exact Vget.X86_64.clearRax _ h.running
  have live : Live c q := by
    refine ⟨h.kept,h.running,h.sp,h.amb,?_,h.direction,h.event,h.room,h.output⟩
    intro r hr
    apply Eq.trans _ (h.saved r hr)
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have pq : q.rip = atByte c.d.a.entry 236 := by change s.rip+2 = _;rw [pc,atByte,BitVec.add_assoc];rfl
  obtain ⟨t,last,out⟩ := store (v := 0) live pq rfl
  exact ⟨_,first.append last,out⟩

theorem exitgood (h : At c (.last .good) s) :
    ∃ t, Route c s ((blocks c.d.a).last .good) t ∧ Finished (model os) c t 1 := by
  have pc : s.rip = atByte c.d.a.entry 227 := h.pc
  let q := set s .rax 1 (atByte c.d.a.entry 232)
  have first : Route c s [ev c.d.a 227] q := by
    refine quiet (i := 66) (op := ⟨.mov .d (.reg .rax) (.imm 1),5⟩)
      (by decide) pc h.running h.kept rfl rfl ?_
    simp [q,set,X86.step,Cpu.stopped,h.running,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setRip,
      Regs.get,Regs.set,Value.trunc,Value.writeView,Size.mask,pc,atByte,BitVec.add_assoc]
  have live : Live c q := h.toLive.setReg .rax (by simp) 1 _
  have jump := go232 live.kept live.running rfl
  have ready : Live c {q with rip := atByte c.d.a.entry 236} := ⟨live.kept,live.running,live.sp,
    live.amb,live.saved,live.direction,live.event,live.room,live.output⟩
  obtain ⟨t,last,out⟩ := store (v := 1) ready rfl rfl
  exact ⟨_,first.append (jump.append last),out⟩

theorem exitunknown (h : At c (.last .unknown) s) :
    ∃ t, Route c s ((blocks c.d.a).last .unknown) t ∧ Finished (model os) c t 0 := by
  have pc : s.rip = atByte c.d.a.entry 98 := h.pc
  have jump := go98 h.kept h.running pc
  have atNext : At c (.last .bad) {s with rip := atByte c.d.a.entry 234} := by
    exact ⟨⟨h.kept,h.running,h.sp,h.amb,h.saved,h.direction,h.event,h.room,h.output⟩,rfl,True.intro⟩
  obtain ⟨t,last,out⟩ := exitbad atNext
  exact ⟨_,jump.append last,out⟩

theorem exitopened (h : At c (.last .opened) s) :
    ∃ t, Route c s ((blocks c.d.a).last .opened) t ∧ Finished (model os) c t 1 := by
  have pc : s.rip = atByte c.d.a.entry 180 := h.pc
  have jump := go180 h.kept h.running pc
  have atNext : At c (.last .good) {s with rip := atByte c.d.a.entry 227} := by
    exact ⟨⟨h.kept,h.running,h.sp,h.amb,h.saved,h.direction,h.event,h.room,h.output⟩,rfl,True.intro⟩
  obtain ⟨t,last,out⟩ := exitgood atNext
  exact ⟨_,jump.append last,out⟩

theorem exitwritten (h : At c (.last .written) s) :
    ∃ t, Route c s ((blocks c.d.a).last .written) t ∧ Finished (model os) c t 1 := by
  have pc : s.rip = atByte c.d.a.entry 201 := h.pc
  have jump := go201 h.kept h.running pc
  have atNext : At c (.last .good) {s with rip := atByte c.d.a.entry 227} := by
    exact ⟨⟨h.kept,h.running,h.sp,h.amb,h.saved,h.direction,h.event,h.room,h.output⟩,rfl,True.intro⟩
  obtain ⟨t,last,out⟩ := exitgood atNext
  exact ⟨_,jump.append last,out⟩

theorem exitclosed (h : At c (.last .closed) s) :
    ∃ t, Route c s ((blocks c.d.a).last .closed) t ∧ Finished (model os) c t 1 := by
  have pc : s.rip = atByte c.d.a.entry 209 := h.pc
  have jump := go209 h.kept h.running pc
  have atNext : At c (.last .good) {s with rip := atByte c.d.a.entry 227} := by
    exact ⟨⟨h.kept,h.running,h.sp,h.amb,h.saved,h.direction,h.event,h.room,h.output⟩,rfl,True.intro⟩
  obtain ⟨t,last,out⟩ := exitgood atNext
  exact ⟨_,jump.append last,out⟩

end Quic.CheckEvent.X86_64
