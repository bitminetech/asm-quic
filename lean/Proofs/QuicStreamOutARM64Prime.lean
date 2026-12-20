import Proofs.QuicStreamOutCells
import Proofs.QuicStreamOutARM64ControlSites

namespace Quic.StreamOut.ARM64
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

def controlSlots (a : Invocation os) : List (Nat × Address) :=
  (8,8)::(80,a.b.cursor)::saved a.initial

structure Primed (a : Invocation os) (t : Arm64.State) : Prop where
  frame : Framed a t
  pc : t.pc = a.b.entry + 112
  bank : Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem) (controlSlots a)
  sp : t.sp = a.b.fp os.profile
  arena : reg t 27 = a.b.arena
  packet : reg t 23 = a.b.packet
  stream : reg t 20 = a.b.stream
  connection : reg t 19 = a.b.connection
  cursor : reg t 21 = a.b.cursor
  limit : reg t 22 = a.b.cursor + BitVec.ofNat 64 a.b.q.room
  slot : reg t 25 = a.b.q.slot.toBitVec.setWidth 64
  report : reg t 28 = a.b.report
  space : reg t 26 = a.b.request+16
  live : t.status = .Running
  vectors : t.vregs = a.initial.vregs
  platform : reg t 18 = reg a.initial 18

def primeLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+100,4,[(.read,cell p b 8,8)]⟩,
   ⟨b.entry+104,4,[]⟩,
   ⟨b.entry+108,4,[(.write,cell p b 8,8)]⟩]

theorem primeControls (e : Loaded l a) (h : AfterIndex a s) :
    ∃ t, Path engine os.profile a.b (primeLog os.profile a.b) s t ∧ Primed a t ∧
      Scoped os.profile a.b (primeLog os.profile a.b) := by
  have g := e.geometry
  have hit : (8,a.b.q.slot.toBitVec.setWidth 64) ∈ returnedSlots a := List.mem_cons_self
  have rd := h.bank.cellRead g hit
  have valid := h.bank.cellValid g hit
  have wr := g.cellWrite (i := 8) (by cases os <;> decide)
  have old : Installed os.profile a.b (bytes a.initial.mem) (bytes s.mem)
      ((80,a.b.cursor)::saved a.initial) :=
    h.bank.drop.drop
  have loc : s.sp+8 = cell os.profile a.b 8 := by rw [h.sp];rfl
  have value : s.mem.read64 (s.sp+8) = a.b.q.slot.toBitVec.setWidth 64 := by
    rw [loc,read_word _ _ valid]
    exact h.bank.value _ _ hit
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u1 := inst100 s
  have r0 := at_inst100 e h.frame h.live h.pc al (h.frame.read e _ _ (by rw [loc];exact rd))
  change Path engine os.profile a.b [⟨a.b.entry+100,4,[(.read,s.sp+8,8)]⟩] s u1 at r0
  rw [loc] at r0
  have f1 : Framed a u1 := h.frame
  have p1 : u1.pc = a.b.entry + 104 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc]; rfl
  let u2 := inst104 u1
  have r1 := at_inst104 e f1 h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+104,4,[]⟩] u1 u2 at r1
  have f2 : Framed a u2 := f1
  have p2 : u2.pc = a.b.entry + 108 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst108 u2
  have loc2 : u2.sp+8 = cell os.profile a.b 8 := by
    change s.sp+8 = _
    rw [h.sp]; rfl
  have r2 := at_inst108 e f2 h.live p2 al (f2.write e _ _ (by rw [loc2];exact wr))
  change Path engine os.profile a.b [⟨a.b.entry+108,4,[(.write,u2.sp+8,8)]⟩] u2 u3 at r2
  rw [loc2] at r2
  obtain ⟨f3,mem2⟩ := store_at e f2 (t := u3) (w := 8) wr
    (by rw [← loc2];rfl)
  have bank3 := old.push (i := 8) (w := 8) g
    (by cases os <;> decide) (by decide) (by simp [saved]) mem2
  have p3 : u3.pc = a.b.entry + 112 := by
    change u2.pc + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  refine ⟨u3,r0.append (r1.append r2),⟨f3,p3,bank3,h.sp,h.arena,h.packet,h.stream,
    h.connection,h.cursor,h.limit,value,h.report,h.space,h.live,h.vectors,h.platform⟩,?_⟩
  refine Scoped.cons (g.observed (d := 100)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 8,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 104)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 108)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 8,8)) wr)) ?_
  exact .empty

end Quic.StreamOut.ARM64
