import Proofs.QuicPacketBuildARM64CheckCount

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

variable {n : Nat}

open Quic.TPRead.Registered (readsImage)

open Quic.AppFrames.Registered (Views)
variable {xs : List UInt8} {gap : Nat} {d : FrameMap os.profile} {t : Arm64.State} {es : FramesLog}

open Quic.StreamFree.Registered (wordAt written)
open Quic.TPWrite.ARM64 (read_word)

def publishLog (b : Buffers) : List Event :=
  [⟨b.entry+516,4,[(.write,b.packet+16,8)]⟩,
   ⟨b.entry+520,4,[(.read,b.sprec+8,8)]⟩,
   ⟨b.entry+524,4,[]⟩,
   ⟨b.entry+528,4,[(.write,b.sprec+8,8)]⟩]

theorem publishScope (e : Loaded l a) : Scoped os.profile a.b (publishLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 516)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.packet+16,8)) (g.countWrite))) ?_
  refine Scoped.cons (g.observed (d := 520)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.sprec+8,8)) (g.numberRead))) ?_
  refine Scoped.cons (g.observed (d := 524)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 528)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.sprec+8,8)) (numberWrite _ _))) ?_
  exact .empty

theorem publish (e : Loaded l a) (c : Pending a s) (ne : payloadSize a.b (bytes a.initial.mem) ≠ 0) :
    ∃ t, Path engine os.profile a.b (publishLog a.b) s t ∧ AtReturn a t := by
  have h := c.active
  have g := e.geometry
  have p0 : s.pc = a.b.entry+516 := h.pc
  let u1 := inst516 s
  have r0 := at_inst516 (s := s) e h.frame h.live p0 (h.frame.write e _ _ (by rw [h.packet];exact g.countWrite))
  change Path engine os.profile a.b [⟨a.b.entry+516,4,[(.write,reg s 23+16,8)]⟩] s u1 at r0
  rw [h.packet] at r0
  have value : reg s 9 = BitVec.ofNat 64 (payloadSize a.b (bytes a.initial.mem)) := c.value
  obtain ⟨f1,store⟩ := store_at (t := u1) (w := BitVec.ofNat 64 (payloadSize a.b (bytes a.initial.mem))) e h.frame g.countWrite
    (by rw [← h.packet,← value];rfl)
  have count : bytes u1.mem = counted a.b (bytes s.mem) (payloadSize a.b (bytes a.initial.mem)) := store
  have number := c.reply.countedNumber g count
  have ptr : reg u1 26 = a.b.sprec := c.sprec
  have p1 : u1.pc = a.b.entry+520 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst520 u1
  have r1 := at_inst520 (s := u1) e f1 h.live p1 (f1.read e _ _ (by rw [ptr];exact g.numberRead))
  change Path engine os.profile a.b [⟨a.b.entry+520,4,[(.read,reg u1 26+8,8)]⟩] u1 u2 at r1
  rw [ptr] at r1
  have p2 : u2.pc = a.b.entry+524 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst524 u2
  have r2 := at_inst524 (s := u2) e f1 h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+524,4,[]⟩] u2 u3 at r2
  have more : reg u3 26 = a.b.sprec := c.sprec
  have p3 : u3.pc = a.b.entry+528 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst528 u3
  have r3 := at_inst528 (s := u3) e f1 h.live p3 (Framed.write (s := u3) e f1 _ _ (by rw [more];exact numberWrite _ _))
  change Path engine os.profile a.b [⟨a.b.entry+528,4,[(.write,reg u3 26+8,8)]⟩] u3 u4 at r3
  rw [more] at r3
  have p4 : u4.pc = a.b.entry+532 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  have val : u1.mem.read64 (reg u1 26+8) = a.b.number.toBitVec := by
    rw [ptr]
    exact (read_word _ _ (subvalid g.state (g.spaceRead (i := 8) (by decide)))).trans number
  obtain ⟨fr,save⟩ := store_at (s := u3) (t := u4) (w := a.b.number.toBitVec+1)
    e f1 (numberWrite os.profile a.b) (by rw [← more,← val];rfl)
  refine ⟨_,r0.append (r1.append (r2.append (r3))),⟨fr,p4,h.sp,h.arena,h.packet,h.connection,h.cursor,h.output,h.space,h.live,h.vectors,h.platform⟩,c.reply.finish g ?_⟩
  rw [committed,if_neg ne,← count]
  exact save

end Quic.PacketBuild.ARM64
