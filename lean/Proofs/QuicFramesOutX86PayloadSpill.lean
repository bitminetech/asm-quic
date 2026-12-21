import Proofs.QuicFramesOutPayloadMask
import Proofs.QuicFramesOutX86PayloadArgs
import Proofs.QuicFramesOutCryptoPlan

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.X86_64 (read_word)
variable {n : Nat}

variable {q : Quic.FramesOut.State}


structure Pointers (a : Invocation os) (s : Cpu) (i : Nat) (q : Quic.FramesOut.State) : Prop where
  active : Active a s i (sizeCursor a.b q)
  dst : s.regs.rdi = (a.b.atByte (payloadStart a.b q))
  src : s.regs.rsi = (sourceAt a.b q)
  count : s.regs.rdx = sendWord a.b q
  state : ∃ m, Installed os.profile a.b m (bytes s.mem) (cryptoSlots a q) ∧
    DataView os.profile a.b (bytes a.initial.mem) m (headerState a.b q)

theorem sumPointer (b : Buffers) (q : Quic.FramesOut.State) :
    b.atByte (payloadStart b q) + sendWord b q = b.atByte (payloadEnd b q) :=
  atByte_add b (payloadStart b q) (sendCount b q)

def spillLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+898,8,[(.write,cell p b 144,8)]⟩,
   ⟨b.entry+906,4,[]⟩,
   ⟨b.entry+910,8,[(.write,cell p b 152,8)]⟩,
   ⟨b.entry+918,8,[]⟩]

theorem spillScope (e : Loaded l a) : Scoped os.profile a.b (spillLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 898)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 144,8)) (g.cellWrite (i := 144) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 906)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 910)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 152,8)) (g.cellWrite (i := 152) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 918)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem spill (e : Loaded l a) (before : Pointers a s 898 q) :
    ∃ t, Path engine os.profile a.b (spillLog os.profile a.b) s t ∧ BeforeCopy a t q := by
  have h := before.active
  have g := e.geometry
  obtain ⟨m,bank,view⟩ := before.state
  have wr0 := g.cellWrite (i := 144) (by cases os <;> decide)
  have loc0 : s.regs.rsp+144 = cell os.profile a.b 144 := by
    rw [h.sp];rfl
  have wr1 := g.cellWrite (i := 152) (by cases os <;> decide)
  have loc1 : s.regs.rsp+152 = cell os.profile a.b 152 := by
    rw [h.sp];rfl
  have p0 : s.rip = a.b.entry+898 := h.pc
  let u1 := inst898 s
  have r0 := at_inst898 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,8,[(.write,s.regs.rsp+144,8)]⟩] s u1 at r0
  rw [p0,loc0] at r0
  obtain ⟨fr0,mem0⟩ := store_at e h.frame (t := u1) (w := sendWord a.b q) wr0
    (by rw [← loc0,← before.count] <;> rfl)
  have bank0 := bank.push (i := 144) (w := sendWord a.b q) g
    (by cases os <;> decide) (by decide) (by simp [cryptoSlots,dataSlots,saved]) mem0
  have p1 : u1.rip = a.b.entry+906 := by
    change s.rip+8 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst906 u1
  have r1 := at_inst906 (s := u1) e fr0 h.live p1
  change Path engine os.profile a.b [⟨u1.rip,4,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+910 := by
    change u1.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst910 u2
  have r2 := at_inst910 (s := u2) e fr0 h.live p2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,8,[(.write,s.regs.rsp+152,8)]⟩] u2 u3 at r2
  rw [p2,loc1] at r2
  obtain ⟨fr1,mem1⟩ := store_at e fr0 (t := u3) (w := a.b.atByte (payloadEnd a.b q)) wr1
    (by rw [← loc1,← sumPointer,← before.dst,← before.count] <;> rfl)
  have bank1 := bank0.push (i := 152) (w := a.b.atByte (payloadEnd a.b q)) g
    (by cases os <;> decide) (by decide) (by simp [cryptoSlots,dataSlots,saved]) mem1
  have p3 : u3.rip = a.b.entry+918 := by
    change u2.rip+8 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst918 u3
  have r3 := at_inst918 (s := u3) e fr1 h.live p3
  change Path engine os.profile a.b [⟨u3.rip,8,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have p4 : u4.rip = a.b.entry+926 := by
    change u3.rip+8 = _
    rw [p3,BitVec.add_assoc];rfl
  refine ⟨u4,r0.append (r1.append (r2.append (r3))),⟨fr1,p4,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,before.dst,before.src,?_,m,bank1,view⟩
  change s.regs.rsp+144 = _
  rw [h.sp];cases os <;> rfl

end Quic.FramesOut.X86_64
