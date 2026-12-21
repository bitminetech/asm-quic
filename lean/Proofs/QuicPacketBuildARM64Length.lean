import Proofs.QuicPacketBuildARM64LengthSites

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

def lengthLog (b : Buffers) : List Event :=
  [⟨b.entry+376,4,[]⟩,
   ⟨b.entry+380,4,[(.write,b.packet+56,8)]⟩,
   ⟨b.entry+384,4,[]⟩,
   ⟨b.entry+388,4,[]⟩]

theorem lengthScope (e : Loaded l a) : Scoped os.profile a.b (lengthLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 376)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 380)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.packet+56,8)) (show writes os.profile a.b (a.b.packet+56) 8 from .inr (.inl (g.packetWord (i := 56) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 384)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 388)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem lengthPath (e : Loaded l a) {xs : List UInt8} (c : LengthReady a s xs)
    (fit : a.b.start+(xs.length+2)+4 ≤ 1184) :
    ∃ t, Path engine os.profile a.b (lengthLog a.b) s t ∧
      NumberReady a t xs 2 := by
  have h := c.active
  have g := e.geometry
  have hit := g.packetWord (i := 56) (by decide)
  have wr : writes os.profile a.b (a.b.packet+56) 8 := .inr (.inl hit)
  have loc : reg s 23+56 = a.b.packet+56 := by rw [h.packet]
  have off : reg s 24-reg s 22 = BitVec.ofNat 64 (a.b.start+xs.length) := by
    rw [c.dst,h.output,lengthOffset]
  have dest : reg s 24+2 = a.b.atByte (xs.length+2) := by
    rw [c.dst,skipLength]
  have p0 : s.pc = a.b.entry+376 := h.pc
  let u1 := inst376 s
  have r0 := at_inst376 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+376,4,[]⟩] s u1 at r0
  have p1 : u1.pc = a.b.entry+380 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst380 u1
  have r1 := at_inst380 (s := u1) e h.frame h.live p1 (h.frame.write e _ _ (by change writes _ _ (reg s 23+56) 8;rw [loc];exact wr))
  change Path engine os.profile a.b [⟨a.b.entry+380,4,[(.write,reg s 23+56,8)]⟩] u1 u2 at r1
  rw [loc] at r1
  obtain ⟨f,store⟩ := store_at e (s := s) h.frame (t := u2) (w := BitVec.ofNat 64 (a.b.start+xs.length))
    wr (by rw [← loc,← off];rfl)
  have placed := c.placed.reserve g fit store
  have p2 : u2.pc = a.b.entry+384 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst384 u2
  have r2 := at_inst384 (s := u2) e f h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+384,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+388 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst388 (s := u3) e f h.live p3
  refine ⟨_,(r0.append (r1.append (r2))).append r3,⟨f,?_,h.sp,h.arena,h.packet,h.connection,h.cursor,h.output,h.space,h.live,h.vectors,h.platform⟩,c.sprec,placed,dest⟩
  change u3.pc+56 = _
  rw [p3,BitVec.add_assoc];rfl

end Quic.PacketBuild.ARM64
