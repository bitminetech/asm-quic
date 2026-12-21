import Proofs.QuicPacketBuildARM64FeedSites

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

variable {xs : List (Nat × Address)}

def feedRetryLog (pr : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+292,4,[]⟩,
   ⟨b.entry+300,4,[(.read,localPtr pr b 32,8)]⟩,
   ⟨b.entry+304,4,[]⟩,
   ⟨b.entry+308,4,[(.read,localPtr pr b 16,8)]⟩,
   ⟨b.entry+312,4,[]⟩]

theorem feedRetryScope (e : Loaded l a) : Scoped os.profile a.b (feedRetryLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 292)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 300)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,localPtr os.profile a.b 32,8)) (show reads os.profile a.b (localPtr os.profile a.b 32) 8 from .inr (.inr (.inr (g.localInside (off := 32) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 304)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 308)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,localPtr os.profile a.b 16,8)) (show reads os.profile a.b (localPtr os.profile a.b 16) 8 from .inr (.inr (.inr (g.localInside (off := 16) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 312)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem feedRetry (e : Loaded l a)
    (res : PutResult a m a.b.cursor (putSaved os.profile (a.b.atByte n) xs) .retry s)
    (fit : a.b.start + n + (VarField.retry.encoded a.b).length ≤ 1184) :
    ∃ t, Path engine os.profile a.b (feedRetryLog os.profile a.b) s t ∧
      Moving a (bytes s.mem) n .retry t 0 (VarField.retry.encoded a.b).length := by
  have g := e.geometry
  have h := res.active
  have dst : s.mem.read64 (s.sp+32) = a.b.atByte n := by
    have val : wordAt (bytes s.mem) (localPtr os.profile a.b 32) = a.b.atByte n :=
      res.slots.value _ _ (.head _)
    have ptr : s.sp+32 = localPtr os.profile a.b 32 := by rw [h.sp];cases os <;> rfl
    rw [ptr]
    exact (read_word _ _ (subvalid g.stack (g.localInside (off := 32) (by decide) (by decide)))).trans val
  have len : s.mem.read64 (s.sp+16) = BitVec.ofNat 64 (VarField.retry.encoded a.b).length := by
    have ptr : s.sp+16 = localPtr os.profile a.b 16 := by rw [h.sp];cases os <;> rfl
    rw [ptr]
    exact (read_word _ _ (subvalid g.stack (g.localInside (off := 16) (by decide) (by decide)))).trans res.current.size
  have src : s.sp+24 = fieldSource os.profile a.b .retry 0 := by
    rw [h.sp,fieldSource,Vput.wireAddress,VarField.out,localPtr,
      show bodyStart os.profile = 0 by cases os <;> rfl,BitVec.add_assoc];rfl
  have p0 : s.pc = a.b.entry + 292 := h.pc
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u1 := {s with pc := s.pc+8}
  have r0 := at_inst292 e h.frame h.live p0
  rw [inst292,if_pos res.zero] at r0
  have p1 : u1.pc = a.b.entry + 300 := by
    change s.pc+8 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst300 u1
  have loc32 : u1.sp+32 = localPtr os.profile a.b 32 := by
    change s.sp+32 = _
    rw [h.sp];cases os <;> rfl
  have r1 := at_inst300 (s := u1) e h.frame h.live p1 al (h.frame.read e _ _ (by rw [loc32];exact .inr (.inr (.inr (g.localInside (off := 32) (by decide) (by decide))))))
  change Path engine os.profile a.b [⟨a.b.entry+300,4,[(.read,u1.sp+32,8)]⟩] u1 u2 at r1
  rw [loc32] at r1
  have p2 : u2.pc = a.b.entry + 304 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst304 u2
  have r2 := at_inst304 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+304,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry + 308 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst308 u3
  have loc16 : u3.sp+16 = localPtr os.profile a.b 16 := by
    change s.sp+16 = _
    rw [h.sp];cases os <;> rfl
  have r3 := at_inst308 (s := u3) e h.frame h.live p3 al (h.frame.read e _ _ (by rw [loc16];exact .inr (.inr (.inr (g.localInside (off := 16) (by decide) (by decide))))))
  change Path engine os.profile a.b [⟨a.b.entry+308,4,[(.read,u3.sp+16,8)]⟩] u3 u4 at r3
  rw [loc16] at r3
  have p4 : u4.pc = a.b.entry + 312 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst312 u4
  have r4 := at_inst312 (s := u4) e h.frame h.live p4
  change Path engine os.profile a.b [⟨a.b.entry+312,4,[]⟩] u4 u5 at r4
  have p5 : u5.pc = a.b.entry + 316 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  have pc : u5.pc = a.b.entry + BitVec.ofNat 64 (progressPC .retry (VarField.retry.encoded a.b).length) := by
    rw [progressPC,if_neg (Nat.ne_of_gt (VarField.retry.positive _))]
    exact p5
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append (r4)))),
    ⟨h.frame,pc,h.sp,h.arena,h.packet,h.connection,h.cursor,h.output,h.space,
      h.live,h.vectors,h.platform⟩,res.sprec,res.token,dst,Copying.beginCopy res.current fit,Nat.zero_add _,src,?_⟩
  change s.mem.read64 (s.sp+32) + s.mem.read64 (s.sp+16) = _
  rw [dst,len];exact atByte_add _ _ _

end Quic.PacketBuild.ARM64
