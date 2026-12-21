import Proofs.QuicPacketBuildARM64AfterFrames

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

def inspectLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+508,4,[(.read,scratchAt p b 24,8)]⟩,
   ⟨b.entry+512,4,[]⟩]

theorem inspectScope (e : Loaded l a) : Scoped os.profile a.b (inspectLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 508)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,scratchAt os.profile a.b 24,8)) (g.reportRead))) ?_
  refine Scoped.cons (g.observed (d := 512)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

structure Pending (a : Invocation os) (t : Arm64.State) : Prop where
  active : Active a t 516 a.b.cursor
  sprec : reg t 26 = a.b.sprec
  reply : Reported os.profile a.b (bytes a.initial.mem) (bytes t.mem) (kept a)
  value : reg t 9 = (BitVec.ofNat 64 (payloadSize a.b (bytes a.initial.mem)))

theorem checkCount (e : Loaded l a) (c : AfterFrames a s) :
    ∃ t, Path engine os.profile a.b (inspectLog os.profile a.b) s t ∧
      (if payloadSize a.b (bytes a.initial.mem) = 0 then AtReturn a t else Pending a t) := by
  have h := c.active
  have g := e.geometry
  let v := wordAt (bytes s.mem) (scratchAt os.profile a.b 24)
  have eq : v = (BitVec.ofNat 64 (payloadSize a.b (bytes a.initial.mem))) := by
    rw [← c.reply.count]
    rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have test : v = 0 ↔ payloadSize a.b (bytes a.initial.mem) = 0 := by
    rw [← c.reply.count,← BitVec.toNat_inj]
    rfl
  have loc : s.sp+24 = scratchAt os.profile a.b 24 := by rw [h.sp];cases os <;> rfl
  have val : s.mem.read64 (s.sp+24) = v := by
    rw [loc]
    exact read_word _ _ (subvalid g.scratch g.framesOut)
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  have p0 : s.pc = a.b.entry+508 := h.pc
  let u1 := inst508 s
  have r0 := at_inst508 (s := s) e h.frame h.live p0 al (h.frame.read e _ _ (by rw [loc];exact g.reportRead))
  change Path engine os.profile a.b [⟨a.b.entry+508,4,[(.read,s.sp+24,8)]⟩] s u1 at r0
  rw [loc] at r0
  have p1 : u1.pc = a.b.entry+512 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have last := at_inst512 (s := u1) e h.frame h.live p1
  have path : Path engine os.profile a.b (inspectLog os.profile a.b) s (inst512 u1) := by
    exact r0.append last
  have flag : reg u1 9 = v := val
  rw [inst512,flag] at path
  simp only [test] at path
  by_cases take : payloadSize a.b (bytes a.initial.mem) = 0
  · have target : u1.pc+20 = a.b.entry+532 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    simp only [if_pos take] at path ⊢
    erw [target] at path
    exact ⟨_,path,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.output,h.space,h.live,h.vectors,h.platform⟩,c.reply.finish g (by rw [committed,if_pos take];rfl)⟩
  · have target : u1.pc+4 = a.b.entry+516 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    simp only [if_neg take] at path ⊢
    erw [target] at path
    exact ⟨_,path,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.output,h.space,h.live,h.vectors,h.platform⟩,c.sprec,c.reply,val.trans eq⟩
end Quic.PacketBuild.ARM64
