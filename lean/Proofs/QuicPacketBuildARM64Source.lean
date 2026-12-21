import Proofs.QuicPacketBuildARM64Dest
import Proofs.QuicPacketBuildSource

namespace Quic.PacketBuild.ARM64
open Quic.Baseline Quic.PacketBuild.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.ARM64 (read_word)
open Arm64 (ConditionHolds AddWithCarry64)
variable {n : Nat}

open Quic.StreamFrame.Registered (ByteWrite)

def sourceSetupLog (b : Buffers) : List Event :=
  [⟨b.entry+196,4,[]⟩,
   ⟨b.entry+200,4,[(.write,b.atByte (6+b.destinationSize),1)]⟩,
   ⟨b.entry+204,4,[(.read,b.connection+96,8)]⟩,
   ⟨b.entry+208,4,[(.write,b.atByte (7+b.destinationSize),8)]⟩,
   ⟨b.entry+212,4,[]⟩]

theorem sourceSetupScope (e : Loaded l a) : Scoped os.profile a.b (sourceSetupLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 196)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 200)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.atByte (6+a.b.destinationSize),1)) (g.atByteWrite (n := 6+a.b.destinationSize) (by have := g.start;have := g.cid;omega)))) ?_
  refine Scoped.cons (g.observed (d := 204)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+96,8)) (show reads os.profile a.b (a.b.connection+96) 8 from .inl (g.connectionRead (i := 96) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 208)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.atByte (7+a.b.destinationSize),8)) (g.wireEight (n := 7+a.b.destinationSize) (by have := g.start;have := g.cid;omega)))) ?_
  refine Scoped.cons (g.observed (d := 212)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def longCursor (b : Buffers) := b.atByte (15+b.destinationSize)

structure LongHead (a : Invocation os) (s : Arm64.State) : Prop where
  active : Active a s 216 a.b.cursor
  sprec : reg s 26 = a.b.sprec
  placed : Prefix os.profile a.b (bytes a.initial.mem) (bytes s.mem) (kept a)
    (longBytes a.b (bytes a.initial.mem))
  dst : reg s 24 = (longCursor a.b)

theorem sourceSetup (e : Loaded l a) (c : Destination a s) :
    ∃ t, Path engine os.profile a.b (sourceSetupLog a.b) s t ∧
      LongHead a t := by
  have g := e.geometry
  have h := c.active
  have len := g.start
  have lim := g.cid
  have loc : reg s 19+96 = a.b.connection+96 := by rw [h.connection]
  have hit : inside a.b.state (a.b.connection+96) 8 := g.connectionRead (i := 96) (by decide)
  have fit : (a.b.connection+96).toNat+8 ≤ 2^64 := subvalid g.state hit
  have wr := g.wireEight (n := 7+a.b.destinationSize) (by omega)
  have p0 : s.pc = a.b.entry+196 := h.pc
  let u1 := inst196 s
  have r0 := at_inst196 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+196,4,[]⟩] s u1 at r0
  have p1 : u1.pc = a.b.entry+200 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst200 u1
  have r1 := at_inst200 (s := u1) e h.frame h.live p1 (h.frame.write e _ _ (by change writes _ _ (reg s 0) 1;rw [c.dst];exact g.atByteWrite (by omega)))
  change Path engine os.profile a.b [⟨a.b.entry+200,4,[(.write,reg s 0,1)]⟩] u1 u2 at r1
  rw [c.dst] at r1
  obtain ⟨f2,put⟩ := storeByte g h.frame (t := u2) (n := 6+a.b.destinationSize) (by omega) 8
    (by rw [← c.dst];rfl)
  have b2 := c.placed.byte g put (longDestSize _ _).symm (by omega)
  have pos : reg u2 0 = a.b.atByte (7+a.b.destinationSize) := by
    change reg s 0+1 = _
    rw [c.dst,sourceStart]
  have value : u2.mem.read64 (reg s 19+96) = wordAt (bytes a.initial.mem) (a.b.connection+96) := by
    rw [loc,read_word _ _ fit]
    exact b2.read g hit
  have p2 : u2.pc = a.b.entry+204 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst204 u2
  have r2 := at_inst204 (s := u2) e f2 h.live p2 (f2.read e _ _ (by change reads _ _ (reg s 19+96) 8;rw [loc];exact .inl hit))
  change Path engine os.profile a.b [⟨a.b.entry+204,4,[(.read,reg s 19+96,8)]⟩] u2 u3 at r2
  rw [loc] at r2
  have p3 : u3.pc = a.b.entry+208 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst208 u3
  have r3 := at_inst208 (s := u3) e f2 h.live p3 (f2.write e _ _ (by change writes _ _ (reg u2 0) 8;rw [pos];exact wr))
  change Path engine os.profile a.b [⟨a.b.entry+208,4,[(.write,reg u2 0,8)]⟩] u3 u4 at r3
  rw [pos] at r3
  obtain ⟨f4,store⟩ := store_at e (s := u2) f2 (t := u4)
    (w := wordAt (bytes a.initial.mem) (a.b.connection+96)) wr (by rw [← pos,← value];rfl)
  have bank := b2.source g store
  have dest : reg u4 0 = longCursor a.b := by
    change reg u2 0+8 = _
    rw [pos]
    exact sourceEnd a.b 7 8 rfl
  have p4 : u4.pc = a.b.entry+212 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst212 u4
  have r4 := at_inst212 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨a.b.entry+212,4,[]⟩] u4 u5 at r4
  have p5 : u5.pc = a.b.entry+216 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  exact ⟨u5,r0.append (r1.append (r2.append (r3.append (r4)))),
    ⟨f4,p5,h.sp,h.arena,h.packet,h.connection,h.cursor,h.output,h.space,h.live,h.vectors,h.platform⟩,c.sprec,bank,dest⟩

end Quic.PacketBuild.ARM64
