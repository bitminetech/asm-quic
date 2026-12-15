import Proofs.QuicV3X86_64More

namespace Quic.V3.X86_64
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
variable {vs : List Address} {i k j : Nat}

open Quic.Vget.X86_64 (allOnes)

def stored (c : Call os) (s : Cpu) (j : Nat) (v : Address) :=
  {s with mem := s.mem.writeSize .q (c.d.a.slot j) v,rip := s.rip+3}

theorem putField (h : Live c s vs) (lt : vs.length < 4)
    (pc : s.rip = atByte c.d.a.entry 81) (out : s.regs.rdx = c.d.a.slot vs.length)
    {v : Address} (src : s.regs.r9 = v) :
    let t := stored c s vs.length v
    Route c s [putWord c.d.a 81 vs.length] t ∧ Live c t (vs ++ [v]) ∧ t.rip = atByte c.d.a.entry 84 := by
  have ok : CanWrite c.d.a (c.d.a.slot vs.length) 8 := ⟨rfl,_,lt,rfl⟩
  have kept := h.kept.trans (MemoryFrame.word s.mem (c.d.a.slot vs.length) v (slotCells c.d lt))
  refine ⟨tick (i := 24) (op := ⟨.mov .q (.mem {base := some .rdx}) (.reg .r9),3⟩)
    (by decide) pc h.running h.kept rfl ?_ ?_ (fun _ _ bad => by cases bad) ?_,
    ⟨kept,publish (c := c) (s := s) h.written lt v,h.running,h.sp,h.amb,h.saved⟩,?_⟩
  · simp [observe,putWord,Ea.addr,Ea.offset,Regs.get,out,pc]
  · simp [X86.step,Cpu.stopped,h.running,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.writeMem,Cpu.setRip,Ea.addr,Ea.offset,
      Regs.get,Value.trunc,Size.mask,allOnes,out,src,stored]
  · intro x n eq
    change some (c.d.a.slot vs.length,8) = some (x,n) at eq
    cases eq;exact ok
  · change s.rip+3 = _
    rw [pc,atByte,BitVec.add_assoc];rfl

theorem putCursor (h : Live c s vs) (lt : vs.length < 4)
    (pc : s.rip = atByte c.d.a.entry 93) (out : s.regs.rdx = c.d.a.slot vs.length)
    {v : Address} (src : s.regs.r10 = v) :
    let t := stored c s vs.length v
    Route c s [putWord c.d.a 93 vs.length] t ∧ Live c t (vs ++ [v]) ∧ t.rip = atByte c.d.a.entry 96 := by
  have ok : CanWrite c.d.a (c.d.a.slot vs.length) 8 := ⟨rfl,_,lt,rfl⟩
  have kept := h.kept.trans (MemoryFrame.word s.mem (c.d.a.slot vs.length) v (slotCells c.d lt))
  refine ⟨tick (i := 28) (op := ⟨.mov .q (.mem {base := some .rdx}) (.reg .r10),3⟩)
    (by decide) pc h.running h.kept rfl ?_ ?_ (fun _ _ bad => by cases bad) ?_,
    ⟨kept,publish (c := c) (s := s) h.written lt v,h.running,h.sp,h.amb,h.saved⟩,?_⟩
  · simp [observe,putWord,Ea.addr,Ea.offset,Regs.get,out,pc]
  · simp [X86.step,Cpu.stopped,h.running,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.writeMem,Cpu.setRip,Ea.addr,Ea.offset,
      Regs.get,Value.trunc,Size.mask,allOnes,out,src,stored]
  · intro x n eq
    change some (c.d.a.slot vs.length,8) = some (x,n) at eq
    cases eq;exact ok
  · change s.rip+3 = _
    rw [pc,atByte,BitVec.add_assoc];rfl

theorem finish (h : Ready c s vs 0 i) :
    ∃ t, Route c s (blocks c.d.a).finish t ∧ ReturnedWith (model os) c t 0 ∧
      Published c.d.a (t.mem.readSize .q) (vs ++ [num i]) := by
  have len : vs.length = 3 := h.len
  obtain ⟨path,l,pc⟩ := putCursor h.toLive (by omega) h.pc h.output h.pos
  obtain ⟨t,last,out,values⟩ := success l pc
  have step := path.append last
  rw [len] at step
  exact ⟨t,step,out,values⟩

end Quic.V3.X86_64
