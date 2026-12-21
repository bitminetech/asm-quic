import Proofs.QuicPacketBuildARM64PNBytes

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

def pnLog (b : Buffers) (n : Nat) : List Event :=
  [⟨b.entry+444,4,[(.read,b.packet+24,8)]⟩,
   ⟨b.entry+448,4,[]⟩,
   ⟨b.entry+452,4,[(.write,b.atByte n,4)]⟩,
   ⟨b.entry+456,4,[]⟩,
   ⟨b.entry+460,4,[(.write,b.packet+8,8)]⟩]

theorem pnScope (e : Loaded l a) (fit : a.b.start+n+4 ≤ 1184) : Scoped os.profile a.b (pnLog a.b n) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 444)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.packet+24,8)) (show reads os.profile a.b (a.b.packet+24) 8 from .inr (.inr (.inl (g.packetWord (i := 24) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 448)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 452)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.atByte n,4)) (g.wireFour fit))) ?_
  refine Scoped.cons (g.observed (d := 456)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 460)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.packet+8,8)) (show writes os.profile a.b (a.b.packet+8) 8 from .inr (.inl (g.packetWord (i := 8) (by decide)))))) ?_
  exact .empty

structure CompleteHeader (a : Invocation os) (t : Arm64.State) (xs : List UInt8) (gap : Nat) : Prop where
  active : Active a t 464 a.b.cursor
  sprec : reg t 26 = a.b.sprec
  head : HeaderWritten os.profile a.b (bytes a.initial.mem) (bytes t.mem) (kept a) xs gap
  dst : reg t 24 = (a.b.atByte (sizeWithPN xs gap))

theorem pnPath (e : Loaded l a) {xs : List UInt8} {gap : Nat} (c : NumberReady a s xs gap) :
    ∃ t, Path engine os.profile a.b (pnLog a.b (xs.length+gap)) s t ∧
      CompleteHeader a t xs gap := by
  let n := xs.length+gap
  have fit : a.b.start+n+4 ≤ 1184 := c.bytesSet.fit
  have h := c.active
  have g := e.geometry
  have hit : inside a.b.record (a.b.packet+24) 8 := g.packetWord (i := 24) (by decide)
  have valid := subvalid g.record hit
  have wr : writes os.profile a.b (a.b.packet+8) 8 := .inr (.inl (g.packetWord (i := 8) (by decide)))
  have loc : reg s 23+24 = a.b.packet+24 := by rw [h.packet]
  have loc8 : reg s 23+8 = a.b.packet+8 := by rw [h.packet]
  have num : s.mem.read64 (reg s 23+24) = a.b.number.toBitVec := by
    rw [loc,read_word _ _ valid]
    exact c.bytesSet.number g
  have dst : reg s 24 = a.b.atByte n := c.dst
  have lead := c.bytesSet
  have pos : reg s 24+4 = a.b.atByte (sizeWithPN xs gap) := by rw [dst];exact pnEnd _ _ _
  have sizeEq : reg s 24+4-reg s 21 = BitVec.ofNat 64 (sizeWithPN xs gap) := by
    rw [pos,h.cursor,headerOffset]
  have p0 : s.pc = a.b.entry+444 := h.pc
  let u1 := inst444 s
  have r0 := at_inst444 (s := s) e h.frame h.live p0 (h.frame.read e _ _ (by rw [loc];exact .inr (.inr (.inl hit))))
  change Path engine os.profile a.b [⟨a.b.entry+444,4,[(.read,reg s 23+24,8)]⟩] s u1 at r0
  rw [loc] at r0
  have p1 : u1.pc = a.b.entry+448 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst448 u1
  have r1 := at_inst448 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+448,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+452 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst452 u2
  have r2 := at_inst452 (s := u2) e h.frame h.live p2 (h.frame.write e _ _ (by change writes _ _ (reg s 24) 4;rw [dst];exact g.wireFour fit))
  change Path engine os.profile a.b [⟨a.b.entry+452,4,[(.write,reg s 24,4)]⟩] u2 u3 at r2
  rw [dst] at r2
  obtain ⟨f,put⟩ := storeFour g (s := s) h.frame (t := u3) fit
    (pnByte a.b.number.toBitVec 24) (pnByte a.b.number.toBitVec 16)
    (pnByte a.b.number.toBitVec 8) (pnByte a.b.number.toBitVec 0) (by
      change s.mem.write32 (reg s 24) (swapped (s.mem.read64 (reg s 23+24))) = _
      rw [num,dst,pnWrite])
  have p3 : u3.pc = a.b.entry+456 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst456 u3
  have r3 := at_inst456 (s := u3) e f h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+456,4,[]⟩] u3 u4 at r3
  have p4 : u4.pc = a.b.entry+460 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst460 u4
  have r4 := at_inst460 (s := u4) e f h.live p4 (f.write e _ _ (by change writes _ _ (reg s 23+8) 8;rw [loc8];exact wr))
  change Path engine os.profile a.b [⟨a.b.entry+460,4,[(.write,reg s 23+8,8)]⟩] u4 u5 at r4
  rw [loc8] at r4
  obtain ⟨fr,store⟩ := store_at e (s := u3) f (t := u5) (w := BitVec.ofNat 64 (sizeWithPN xs gap))
    wr (by rw [← loc8,← sizeEq];rfl)
  have p5 : u5.pc = a.b.entry+464 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  exact ⟨u5,r0.append (r1.append (r2.append (r3.append (r4)))),⟨fr,p5,h.sp,h.arena,h.packet,h.connection,h.cursor,h.output,h.space,h.live,h.vectors,h.platform⟩,c.sprec,lead.finish g put store,pos⟩

end Quic.PacketBuild.ARM64
