import Proofs.QuicStreamOutCells
import Proofs.QuicStreamOutX86ControlSites

namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

def controlSlots (a : Invocation os) : List (Nat × Address) :=
  (8,8)::(88,a.b.q.slot.toBitVec.setWidth 64)::(112,a.b.gate.spaceFlags.toBitVec)::(104,a.b.cursor)::
    (96,a.b.report)::saved a.initial

structure Primed (a : Invocation os) (t : Cpu) : Prop where
  frame : Framed a t
  pc : t.rip = a.b.entry + 118
  bank : Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem) (controlSlots a)
  sp : t.regs.rsp = a.b.fp os.profile
  arena : t.regs.r15 = a.b.arena
  packet : t.regs.r14 = a.b.packet
  stream : t.regs.rbp = a.b.stream
  connection : t.regs.rbx = a.b.connection
  cursor : t.regs.r12 = a.b.cursor
  limit : t.regs.r13 = a.b.cursor + BitVec.ofNat 64 a.b.q.room
  live : t.ms = none
  direction : t.flags.df = false
  ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient a.initial

def primeLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+99,5,[(.read,cell p b 40,8)]⟩,
   ⟨b.entry+104,5,[(.write,cell p b 88,8)]⟩,
   ⟨b.entry+109,9,[(.write,cell p b 8,8)]⟩]

theorem primeControls (e : Loaded l a) (h : AfterIndex a s) :
    ∃ t, Path engine os.profile a.b (primeLog os.profile a.b) s t ∧ Primed a t ∧
      Scoped os.profile a.b (primeLog os.profile a.b) := by
  have g := e.geometry
  have hit : (40,a.b.q.slot.toBitVec.setWidth 64) ∈ returnedSlots a := List.mem_cons_self
  have rd := h.bank.cellRead g hit
  have valid := h.bank.cellValid g hit
  have wr := g.cellWrite (i := 8) (by cases os <;> decide)
  have old : Installed os.profile a.b (bytes a.initial.mem) (bytes s.mem)
      ((112,a.b.gate.spaceFlags.toBitVec)::(104,a.b.cursor)::(96,a.b.report)::saved a.initial) :=
    h.bank.drop.drop
  have loc : s.regs.rsp+40 = cell os.profile a.b 40 := by rw [h.sp];rfl
  have value : s.mem.readSize .q (s.regs.rsp+40) = a.b.q.slot.toBitVec.setWidth 64 := by
    rw [loc,read_word _ _ valid]
    exact h.bank.value _ _ hit
  have copy := g.cellWrite (i := 88) (by cases os <;> decide)
  let u1 := inst99 s
  have r0 := at_inst99 e h.frame h.live h.pc
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,5,[(.read,s.regs.rsp+40,8)]⟩] s u1 at r0
  rw [h.pc,loc] at r0
  have f1 : Framed a u1 := h.frame
  have p1 : u1.rip = a.b.entry + 104 := by
    change s.rip + 5 = _
    rw [h.pc,BitVec.add_assoc]; rfl
  let u2 := inst104 u1
  have loc1 : u1.regs.rsp+88 = cell os.profile a.b 88 := by
    change s.regs.rsp+88 = _
    rw [h.sp]; rfl
  have r1 := at_inst104 e f1 h.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,5,[(.write,u1.regs.rsp+88,8)]⟩] u1 u2 at r1
  rw [p1,loc1] at r1
  obtain ⟨f2,mem1⟩ := store_at e f1 (t := u2) (w := a.b.q.slot.toBitVec.setWidth 64) copy
    (by rw [← loc1,← value];rfl)
  have bank2 := old.push (i := 88) (w := a.b.q.slot.toBitVec.setWidth 64) g
    (by cases os <;> decide) (by decide) (by simp [saved]) mem1
  have p2 : u2.rip = a.b.entry + 109 := by
    change u1.rip + 5 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst109 u2
  have loc2 : u2.regs.rsp+8 = cell os.profile a.b 8 := by
    change s.regs.rsp+8 = _
    rw [h.sp]; rfl
  have r2 := at_inst109 e f2 h.live p2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,9,[(.write,u2.regs.rsp+8,8)]⟩] u2 u3 at r2
  rw [p2,loc2] at r2
  obtain ⟨f3,mem2⟩ := store_at e f2 (t := u3) (w := 8) wr
    (by rw [← loc2];rfl)
  have bank3 := bank2.push (i := 8) (w := 8) g
    (by cases os <;> decide) (by decide) (by simp [saved]) mem2
  have p3 : u3.rip = a.b.entry + 118 := by
    change u2.rip + 9 = _
    rw [p2,BitVec.add_assoc]; rfl
  refine ⟨u3,r0.append (r1.append r2),⟨f3,p3,bank3,h.sp,h.arena,h.packet,h.stream,
    h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,?_⟩
  refine Scoped.cons (g.observed (d := 99)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 40,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 104)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 88,8)) copy)) ?_
  refine Scoped.cons (g.observed (d := 109)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 8,8)) wr)) ?_
  exact .empty

end Quic.StreamOut.X86_64
