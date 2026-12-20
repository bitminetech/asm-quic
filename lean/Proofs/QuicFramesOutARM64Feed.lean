import Proofs.QuicFramesOutARM64FeedSites

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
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

def feedErrorLog (pr : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+380,4,[]⟩,
   ⟨b.entry+388,4,[(.read,localPtr pr b 32,8)]⟩,
   ⟨b.entry+392,4,[]⟩,
   ⟨b.entry+396,4,[(.read,localPtr pr b 16,8)]⟩,
   ⟨b.entry+400,4,[]⟩]

theorem feedErrorScope (e : Loaded l a) : Scoped os.profile a.b (feedErrorLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 380)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 388)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,localPtr os.profile a.b 32,8)) (show reads os.profile a.b (localPtr os.profile a.b 32) 8 from .inr (.inr (.inr (g.localInside (off := 32) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 392)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 396)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,localPtr os.profile a.b 16,8)) (show reads os.profile a.b (localPtr os.profile a.b 16) 8 from .inr (.inr (.inr (g.localInside (off := 16) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 400)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem feedError (e : Loaded l a)
    (res : PutResult a m n (putSaved os.profile (a.b.atByte n) xs) .error s)
    (fit : a.b.start + n + (VarField.error.encoded a.b).length ≤ 1184) :
    ∃ t, Path engine os.profile a.b (feedErrorLog os.profile a.b) s t ∧
      Moving a (bytes s.mem) n .error t 0 (VarField.error.encoded a.b).length := by
  have g := e.geometry
  have h := res.active
  have dst : s.mem.read64 (s.sp+64) = a.b.atByte n := by
    have val : wordAt (bytes s.mem) (localPtr os.profile a.b 32) = a.b.atByte n :=
      res.slots.value _ _ (.head _)
    have ptr : s.sp+64 = localPtr os.profile a.b 32 := by rw [h.sp];cases os <;> rfl
    rw [ptr]
    exact (read_word _ _ (subvalid g.stack (g.localInside (off := 32) (by decide) (by decide)))).trans val
  have len : s.mem.read64 (s.sp+48) = BitVec.ofNat 64 (VarField.error.encoded a.b).length := by
    have ptr : s.sp+48 = localPtr os.profile a.b 16 := by rw [h.sp];cases os <;> rfl
    rw [ptr]
    exact (read_word _ _ (subvalid g.stack (g.localInside (off := 16) (by decide) (by decide)))).trans res.current.size
  have src : s.sp+56 = fieldSource os.profile a.b .error 0 := by
    rw [h.sp,fieldSource,Vput.wireAddress,VarField.out,localPtr,
      show bodyStart os.profile = 32 by cases os <;> rfl,BitVec.add_assoc];rfl
  have p0 : s.pc = a.b.entry + 380 := h.pc
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u1 := {s with pc := s.pc+8}
  have r0 := at_inst380 e h.frame h.live p0
  rw [inst380,if_pos res.zero] at r0
  have p1 : u1.pc = a.b.entry + 388 := by
    change s.pc+8 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst388 u1
  have loc32 : u1.sp+64 = localPtr os.profile a.b 32 := by
    change s.sp+64 = _
    rw [h.sp];cases os <;> rfl
  have r1 := at_inst388 (s := u1) e h.frame h.live p1 al (h.frame.read e _ _ (by rw [loc32];exact .inr (.inr (.inr (g.localInside (off := 32) (by decide) (by decide))))))
  change Path engine os.profile a.b [⟨a.b.entry+388,4,[(.read,u1.sp+64,8)]⟩] u1 u2 at r1
  rw [loc32] at r1
  have p2 : u2.pc = a.b.entry + 392 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst392 u2
  have r2 := at_inst392 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+392,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry + 396 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst396 u3
  have loc16 : u3.sp+48 = localPtr os.profile a.b 16 := by
    change s.sp+48 = _
    rw [h.sp];cases os <;> rfl
  have r3 := at_inst396 (s := u3) e h.frame h.live p3 al (h.frame.read e _ _ (by rw [loc16];exact .inr (.inr (.inr (g.localInside (off := 16) (by decide) (by decide))))))
  change Path engine os.profile a.b [⟨a.b.entry+396,4,[(.read,u3.sp+48,8)]⟩] u3 u4 at r3
  rw [loc16] at r3
  have p4 : u4.pc = a.b.entry + 400 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst400 u4
  have r4 := at_inst400 (s := u4) e h.frame h.live p4
  change Path engine os.profile a.b [⟨a.b.entry+400,4,[]⟩] u4 u5 at r4
  have p5 : u5.pc = a.b.entry + 404 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  have pc : u5.pc = a.b.entry + BitVec.ofNat 64 (progressPC .error (VarField.error.encoded a.b).length) := by
    rw [progressPC,if_neg (Nat.ne_of_gt (VarField.error.positive _))]
    exact p5
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append (r4)))),
    ⟨h.frame,pc,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,
      h.live,h.vectors,h.platform⟩,dst,Copying.beginCopy res.current fit,Nat.zero_add _,src,?_⟩
  change s.mem.read64 (s.sp+64) + s.mem.read64 (s.sp+48) = _
  rw [dst,len];exact atByte_add _ _ _

def feedOffsetLog (pr : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+704,4,[]⟩,
   ⟨b.entry+712,4,[(.read,localPtr pr b 32,8)]⟩,
   ⟨b.entry+716,4,[]⟩,
   ⟨b.entry+720,4,[(.read,localPtr pr b 16,8)]⟩,
   ⟨b.entry+724,4,[]⟩]

theorem feedOffsetScope (e : Loaded l a) : Scoped os.profile a.b (feedOffsetLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 704)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 712)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,localPtr os.profile a.b 32,8)) (show reads os.profile a.b (localPtr os.profile a.b 32) 8 from .inr (.inr (.inr (g.localInside (off := 32) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 716)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 720)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,localPtr os.profile a.b 16,8)) (show reads os.profile a.b (localPtr os.profile a.b 16) 8 from .inr (.inr (.inr (g.localInside (off := 16) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 724)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem feedOffset (e : Loaded l a)
    (res : PutResult a m n (putSaved os.profile (a.b.atByte n) xs) .offset s)
    (fit : a.b.start + n + (VarField.offset.encoded a.b).length ≤ 1184) :
    ∃ t, Path engine os.profile a.b (feedOffsetLog os.profile a.b) s t ∧
      Moving a (bytes s.mem) n .offset t 0 (VarField.offset.encoded a.b).length := by
  have g := e.geometry
  have h := res.active
  have dst : s.mem.read64 (s.sp+64) = a.b.atByte n := by
    have val : wordAt (bytes s.mem) (localPtr os.profile a.b 32) = a.b.atByte n :=
      res.slots.value _ _ (.head _)
    have ptr : s.sp+64 = localPtr os.profile a.b 32 := by rw [h.sp];cases os <;> rfl
    rw [ptr]
    exact (read_word _ _ (subvalid g.stack (g.localInside (off := 32) (by decide) (by decide)))).trans val
  have len : s.mem.read64 (s.sp+48) = BitVec.ofNat 64 (VarField.offset.encoded a.b).length := by
    have ptr : s.sp+48 = localPtr os.profile a.b 16 := by rw [h.sp];cases os <;> rfl
    rw [ptr]
    exact (read_word _ _ (subvalid g.stack (g.localInside (off := 16) (by decide) (by decide)))).trans res.current.size
  have src : s.sp+56 = fieldSource os.profile a.b .offset 0 := by
    rw [h.sp,fieldSource,Vput.wireAddress,VarField.out,localPtr,
      show bodyStart os.profile = 32 by cases os <;> rfl,BitVec.add_assoc];rfl
  have p0 : s.pc = a.b.entry + 704 := h.pc
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u1 := {s with pc := s.pc+8}
  have r0 := at_inst704 e h.frame h.live p0
  rw [inst704,if_pos res.zero] at r0
  have p1 : u1.pc = a.b.entry + 712 := by
    change s.pc+8 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst712 u1
  have loc32 : u1.sp+64 = localPtr os.profile a.b 32 := by
    change s.sp+64 = _
    rw [h.sp];cases os <;> rfl
  have r1 := at_inst712 (s := u1) e h.frame h.live p1 al (h.frame.read e _ _ (by rw [loc32];exact .inr (.inr (.inr (g.localInside (off := 32) (by decide) (by decide))))))
  change Path engine os.profile a.b [⟨a.b.entry+712,4,[(.read,u1.sp+64,8)]⟩] u1 u2 at r1
  rw [loc32] at r1
  have p2 : u2.pc = a.b.entry + 716 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst716 u2
  have r2 := at_inst716 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+716,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry + 720 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst720 u3
  have loc16 : u3.sp+48 = localPtr os.profile a.b 16 := by
    change s.sp+48 = _
    rw [h.sp];cases os <;> rfl
  have r3 := at_inst720 (s := u3) e h.frame h.live p3 al (h.frame.read e _ _ (by rw [loc16];exact .inr (.inr (.inr (g.localInside (off := 16) (by decide) (by decide))))))
  change Path engine os.profile a.b [⟨a.b.entry+720,4,[(.read,u3.sp+48,8)]⟩] u3 u4 at r3
  rw [loc16] at r3
  have p4 : u4.pc = a.b.entry + 724 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst724 u4
  have r4 := at_inst724 (s := u4) e h.frame h.live p4
  change Path engine os.profile a.b [⟨a.b.entry+724,4,[]⟩] u4 u5 at r4
  have p5 : u5.pc = a.b.entry + 728 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  have pc : u5.pc = a.b.entry + BitVec.ofNat 64 (progressPC .offset (VarField.offset.encoded a.b).length) := by
    rw [progressPC,if_neg (Nat.ne_of_gt (VarField.offset.positive _))]
    exact p5
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append (r4)))),
    ⟨h.frame,pc,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,
      h.live,h.vectors,h.platform⟩,dst,Copying.beginCopy res.current fit,Nat.zero_add _,src,?_⟩
  change s.mem.read64 (s.sp+64) + s.mem.read64 (s.sp+48) = _
  rw [dst,len];exact atByte_add _ _ _

end Quic.FramesOut.ARM64
