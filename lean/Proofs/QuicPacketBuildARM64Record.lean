import Proofs.QuicPacketBuildRecord
import Proofs.QuicPacketBuildARM64RecordSites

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



variable {t : Arm64.State} {d : Address}

def recordLog (b : Buffers) : List Event :=
  [⟨b.entry+108,4,[(.write,b.packet,8)]⟩,
   ⟨b.entry+112,4,[]⟩,
   ⟨b.entry+116,4,[(.write,b.packet+32,8)]⟩,
   ⟨b.entry+120,4,[(.read,b.sprec+8,8)]⟩,
   ⟨b.entry+124,4,[(.write,b.packet+24,8)]⟩,
   ⟨b.entry+128,4,[]⟩]

theorem recordScope (e : Loaded l a) : Scoped os.profile a.b (recordLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 108)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.packet,8)) (show writes os.profile a.b (a.b.packet) 8 from .inr (.inl (g.packetBase))))) ?_
  refine Scoped.cons (g.observed (d := 112)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 116)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.packet+32,8)) (show writes os.profile a.b (a.b.packet+32) 8 from .inr (.inl (g.packetID))))) ?_
  refine Scoped.cons (g.observed (d := 120)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.sprec+8,8)) (show reads os.profile a.b (a.b.sprec+8) 8 from .inl (g.spaceRead (i := 8) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 124)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.packet+24,8)) (show writes os.profile a.b (a.b.packet+24) 8 from .inr (.inl (g.packetWord (i := 24) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 128)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

structure Recorded (a : Invocation os) (t : Arm64.State) : Prop where
  active : Active a t 132 a.b.cursor
  bank : Installed os.profile a.b (numbered a.b (bytes a.initial.mem))
    (bytes t.mem) (kept a)
  sprec : reg t 26 = a.b.sprec
  dst : reg t 24 = a.b.cursor

theorem record (e : Loaded l a) (c : Cleared a s) :
    ∃ t, Path engine os.profile a.b (recordLog a.b) s t ∧ Recorded a t := by
  have h := c.active
  have g := e.geometry
  have w0 : writes os.profile a.b a.b.packet 8 := .inr (.inl g.packetBase)
  have w32 : writes os.profile a.b (a.b.packet+32) 8 := .inr (.inl g.packetID)
  have hit24 : inside a.b.record (a.b.packet+24) 8 := g.packetWord (i := 24) (by decide)
  have w24 : writes os.profile a.b (a.b.packet+24) 8 := .inr (.inl hit24)
  have hit : inside a.b.state (a.b.sprec+8) 8 := g.spaceRead (i := 8) (by decide)
  have fit := subvalid g.state hit
  have loc32 : reg s 23+32 = a.b.packet+32 := by rw [h.packet]
  have loc24 : reg s 23+24 = a.b.packet+24 := by rw [h.packet]
  have loc0 : reg s 23+0 = a.b.packet := by rw [h.packet];simp
  have p0 : s.pc = a.b.entry+108 := h.pc
  let u1 := inst108 s
  have r0 := at_inst108 (s := s) e h.frame h.live p0 (h.frame.write e _ _ (by rw [loc0];exact w0))
  change Path engine os.profile a.b [⟨a.b.entry+108,4,[(.write,reg s 23,8)]⟩] s u1 at r0
  rw [h.packet] at r0
  obtain ⟨f1,m1⟩ := store_at e h.frame (t := u1) (w := BitVec.ofNat 64 a.b.start)
    w0 (by rw [← loc0,← h.cursor];rfl)
  have b1 := c.bank.packetStore g g.packetBase m1
  have p1 : u1.pc = a.b.entry+112 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst112 u1
  have r1 := at_inst112 (s := u1) e f1 h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+112,4,[]⟩] u1 u2 at r1
  have cur : reg u2 21 = a.b.cursor := by
    change reg s 22+reg s 21 = _
    rw [h.cursor,h.output];rfl
  have p2 : u2.pc = a.b.entry+116 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst116 u2
  have r2 := at_inst116 (s := u2) e f1 h.live p2 (f1.write e _ _ (by change writes _ _ (reg s 23+32) 8;rw [loc32];exact w32))
  change Path engine os.profile a.b [⟨a.b.entry+116,4,[(.write,reg s 23+32,8)]⟩] u2 u3 at r2
  rw [loc32] at r2
  obtain ⟨f3,m3⟩ := store_at e (s := u2) f1 (t := u3) (w := BitVec.ofNat 64 a.b.space)
    w32 (by rw [← loc32,← h.space];rfl)
  have b3 : Installed os.profile a.b (identified a.b (bytes a.initial.mem)) (bytes u3.mem) (kept a) :=
    b1.packetStore g g.packetID m3
  have p3 : u3.pc = a.b.entry+120 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst120 u3
  have pn : reg u3 26+8 = a.b.sprec+8 := by
    change reg s 26+8 = _
    rw [c.sprec]
  have value : u3.mem.read64 (reg u3 26+8) = a.b.number.toBitVec := by
    rw [pn,read_word _ _ fit]
    exact b3.number g e.fields (read_word _ _ fit)
  have r3 := at_inst120 (s := u3) e f3 h.live p3 (f3.read e _ _ (by rw [pn];exact .inl hit))
  change Path engine os.profile a.b [⟨a.b.entry+120,4,[(.read,reg u3 26+8,8)]⟩] u3 u4 at r3
  rw [pn] at r3
  have p4 : u4.pc = a.b.entry+124 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst124 u4
  have r4 := at_inst124 (s := u4) e f3 h.live p4 (f3.write e _ _ (by change writes _ _ (reg s 23+24) 8;rw [loc24];exact w24))
  change Path engine os.profile a.b [⟨a.b.entry+124,4,[(.write,reg s 23+24,8)]⟩] u4 u5 at r4
  rw [loc24] at r4
  obtain ⟨fr,mem⟩ := store_at e (s := u4) f3 (t := u5) (w := a.b.number.toBitVec)
    w24 (by rw [← loc24,← value];rfl)
  have bank := b3.packetStore g hit24 mem
  have p5 : u5.pc = a.b.entry+128 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  let u6 := inst128 u5
  have r5 := at_inst128 (s := u5) e fr h.live p5
  change Path engine os.profile a.b [⟨a.b.entry+128,4,[]⟩] u5 u6 at r5
  have p6 : u6.pc = a.b.entry+132 := by
    change u5.pc+4 = _
    rw [p5,BitVec.add_assoc];rfl
  exact ⟨u6,r0.append (r1.append (r2.append (r3.append (r4.append (r5))))),
    ⟨⟨fr,p6,h.sp,h.arena,h.packet,h.connection,cur,h.output,h.space,h.live,h.vectors,h.platform⟩,
      bank,c.sprec,cur⟩⟩

end Quic.PacketBuild.ARM64
