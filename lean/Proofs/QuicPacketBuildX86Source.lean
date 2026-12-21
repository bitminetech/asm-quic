import Proofs.QuicPacketBuildX86Dest
import Proofs.QuicPacketBuildSource

namespace Quic.PacketBuild.X86_64
open X86
open Quic.Baseline Quic.PacketBuild.Registered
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

open Quic.StreamFrame.Registered (ByteWrite)

def sourceSetupLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+175,3,[]⟩,
   ⟨b.entry+178,3,[(.write,b.atByte (6+b.destinationSize),1)]⟩,
   ⟨b.entry+181,4,[(.read,b.connection+96,8)]⟩,
   ⟨b.entry+185,4,[(.write,b.atByte (7+b.destinationSize),8)]⟩,
   ⟨b.entry+189,4,[]⟩,
   ⟨b.entry+193,5,[(.write,cell p b 8,8)]⟩]

theorem sourceSetupScope (e : Loaded l a) : Scoped os.profile a.b (sourceSetupLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 175)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 178)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.atByte (6+a.b.destinationSize),1)) (g.atByteWrite (n := 6+a.b.destinationSize) (by have := g.start;have := g.cid;omega)))) ?_
  refine Scoped.cons (g.observed (d := 181)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+96,8)) (show reads os.profile a.b (a.b.connection+96) 8 from .inl (g.connectionRead (i := 96) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 185)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.atByte (7+a.b.destinationSize),8)) (g.wireEight (n := 7+a.b.destinationSize) (by have := g.start;have := g.cid;omega)))) ?_
  refine Scoped.cons (g.observed (d := 189)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 193)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 8,8)) (g.cellWrite (i := 8) (by cases os <;> decide)))) ?_
  exact .empty

def longCursor (b : Buffers) := b.atByte (15+b.destinationSize)

structure LongHead (a : Invocation os) (s : Cpu) : Prop where
  active : Active a s 198 a.b.cursor
  placed : Prefix os.profile a.b (bytes a.initial.mem) (bytes s.mem) ((8,longCursor a.b) :: kept a)
    (longBytes a.b (bytes a.initial.mem))
  dst : s.regs.rax = longCursor a.b

theorem sourceSetup (e : Loaded l a) (c : Destination a s) :
    ∃ t, Path engine os.profile a.b (sourceSetupLog os.profile a.b) s t ∧
      LongHead a t := by
  have g := e.geometry
  have h := c.active
  have len := g.start
  have lim := g.cid
  have loc : s.regs.rbx+96 = a.b.connection+96 := by rw [h.connection]
  have hit : inside a.b.state (a.b.connection+96) 8 := g.connectionRead (i := 96) (by decide)
  have fit : (a.b.connection+96).toNat+8 ≤ 2^64 := subvalid g.state hit
  have wr := g.wireEight (n := 7+a.b.destinationSize) (by omega)
  have p0 : s.rip = a.b.entry+175 := h.pc
  let u1 := inst175 s
  have r0 := at_inst175 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+178 := by
    change s.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst178 u1
  have r1 := at_inst178 (s := u1) e h.frame h.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,3,[(.write,s.regs.rdi,1)]⟩] u1 u2 at r1
  rw [p1,c.dst] at r1
  obtain ⟨f2,put⟩ := storeByte g h.frame (t := u2) (n := 6+a.b.destinationSize) (by omega) 8
    (by rw [← c.dst];rfl)
  have b2 := c.placed.byte g put (longDestSize _ _).symm (by omega)
  have pos : s.regs.rdi+1 = a.b.atByte (7+a.b.destinationSize) := by
    change s.regs.rdi+1 = _
    rw [c.dst,sourceStart]
  have value : u2.mem.readSize .q (s.regs.rbx+96) = wordAt (bytes a.initial.mem) (a.b.connection+96) := by
    rw [loc,read_word _ _ fit]
    exact b2.read g hit
  have p2 : u2.rip = a.b.entry+181 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst181 u2
  have r2 := at_inst181 (s := u2) e f2 h.live p2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,4,[(.read,s.regs.rbx+96,8)]⟩] u2 u3 at r2
  rw [p2,loc] at r2
  have p3 : u3.rip = a.b.entry+185 := by
    change u2.rip+4 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst185 u3
  have r3 := at_inst185 (s := u3) e f2 h.live p3
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r3
  change Path engine os.profile a.b [⟨u3.rip,4,[(.write,s.regs.rdi+1,8)]⟩] u3 u4 at r3
  rw [p3,pos] at r3
  obtain ⟨f4,store⟩ := store_at e (s := u2) f2 (t := u4)
    (w := wordAt (bytes a.initial.mem) (a.b.connection+96)) wr (by rw [← pos,← value];rfl)
  have bank := b2.source g store
  have dest : s.regs.rdi+9 = longCursor a.b := by
    change s.regs.rdi+9 = _
    rw [c.dst]
    exact sourceEnd a.b 6 9 rfl
  have p4 : u4.rip = a.b.entry+189 := by
    change u3.rip+4 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst189 u4
  have r4 := at_inst189 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨u4.rip,4,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have slot : s.regs.rsp+8 = cell os.profile a.b 8 := by rw [h.sp];rfl
  have p5 : u5.rip = a.b.entry+193 := by
    change u4.rip+4 = _
    rw [p4,BitVec.add_assoc];rfl
  let u6 := inst193 u5
  have r5 := at_inst193 (s := u5) e f4 h.live p5
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r5
  change Path engine os.profile a.b [⟨u5.rip,5,[(.write,s.regs.rsp+8,8)]⟩] u5 u6 at r5
  rw [p5,slot] at r5
  obtain ⟨fr,write⟩ := store_at e (s := u4) f4 (t := u6) (w := longCursor a.b)
    (g.cellWrite (i := 8) (by cases os <;> decide)) (by rw [← slot,← dest];rfl)
  have after := bank.push g (i := 8) (by cases os <;> decide) (by decide)
    (by simp [kept,dataSlots,saved]) write
  have p6 : u6.rip = a.b.entry+198 := by
    change u5.rip+5 = _
    rw [p5,BitVec.add_assoc];rfl
  exact ⟨u6,r0.append (r1.append (r2.append (r3.append (r4.append (r5))))),
    ⟨fr,p6,h.sp,h.arena,h.packet,h.space,h.connection,h.cursor,h.output,h.live,h.direction,h.ambient⟩,after,dest⟩

end Quic.PacketBuild.X86_64
