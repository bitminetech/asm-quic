import Proofs.QuicFramesOutARM64GateTestSites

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

variable {n : Nat}

open Quic.StreamFree.Registered (wordAt)

def cryptoGateTestLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+612,4,[(.read,cell p b 88,8)]⟩,
   ⟨b.entry+616,4,[]⟩]

theorem cryptoGateTestScope (e : Loaded l a) : Scoped os.profile a.b (cryptoGateTestLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 612)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 88,8)) (.inr (.inr (.inr (subinside (Geometry.scratchStack _ _) (g.frameWord (off := 88) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 616)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem cryptoGateTest (e : Loaded l a) (h : Active a s 612 n) {v : Address}
    (answer : wordAt (bytes s.mem) (localPtr os.profile a.b 56) = v) :
    ∃ t, Path engine os.profile a.b (cryptoGateTestLog os.profile a.b) s t ∧ t.mem = s.mem ∧ reg t 0 = v ∧
      Active a t (if v = 0 then 952 else 620) n := by
  have g := e.geometry
  have addr : localPtr os.profile a.b 56 = cell os.profile a.b 88 := by cases os <;> rfl
  have loc : s.sp+88 = cell os.profile a.b 88 := by
    rw [h.sp];rfl
  have value : s.mem.read64 (s.sp+88) = v := by
    rw [loc,← addr,Quic.TPWrite.ARM64.read_word _ _ (subvalid g.stack (g.gateLocalInside (off := 56) (by decide) (by decide))),answer]
  let u := inst612 s
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  have rd : reads os.profile a.b (cell os.profile a.b 88) 8 :=
    .inr (.inr (.inr (subinside (Geometry.scratchStack _ _)
      (g.frameWord (off := 88) (by cases os <;> decide) (by decide)))))
  have r0 := at_inst612 e h.frame h.live h.pc al (h.frame.read e _ _ (by rw [loc];exact rd))
  change Path engine os.profile a.b [⟨a.b.entry+612,4,[(.read,s.sp+88,8)]⟩] s u at r0
  rw [loc] at r0
  have p1 : u.pc = a.b.entry+616 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst616 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (cryptoGateTestLog os.profile a.b) s (inst616 u) := by
    exact r0.append r1
  have val : reg u 0 = v := value
  rw [inst616,val] at path
  by_cases take : v = 0
  · have target : u.pc+336 = a.b.entry+952 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    simp only [if_pos take,target] at path ⊢
    exact ⟨_,path,rfl,val,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u.pc+4 = a.b.entry+620 := by rw [p1,BitVec.add_assoc];rfl
    simp only [if_neg take,target] at path ⊢
    exact ⟨_,path,rfl,val,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩

def pingGateTestLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1112,4,[(.read,cell p b 88,8)]⟩,
   ⟨b.entry+1116,4,[]⟩]

theorem pingGateTestScope (e : Loaded l a) : Scoped os.profile a.b (pingGateTestLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1112)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 88,8)) (.inr (.inr (.inr (subinside (Geometry.scratchStack _ _) (g.frameWord (off := 88) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 1116)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem pingGateTest (e : Loaded l a) (h : Active a s 1112 n) {v : Address}
    (answer : wordAt (bytes s.mem) (localPtr os.profile a.b 56) = v) :
    ∃ t, Path engine os.profile a.b (pingGateTestLog os.profile a.b) s t ∧ t.mem = s.mem ∧ reg t 0 = v ∧
      Active a t (if v = 0 then 1160 else 1120) n := by
  have g := e.geometry
  have addr : localPtr os.profile a.b 56 = cell os.profile a.b 88 := by cases os <;> rfl
  have loc : s.sp+88 = cell os.profile a.b 88 := by
    rw [h.sp];rfl
  have value : s.mem.read64 (s.sp+88) = v := by
    rw [loc,← addr,Quic.TPWrite.ARM64.read_word _ _ (subvalid g.stack (g.gateLocalInside (off := 56) (by decide) (by decide))),answer]
  let u := inst1112 s
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  have rd : reads os.profile a.b (cell os.profile a.b 88) 8 :=
    .inr (.inr (.inr (subinside (Geometry.scratchStack _ _)
      (g.frameWord (off := 88) (by cases os <;> decide) (by decide)))))
  have r0 := at_inst1112 e h.frame h.live h.pc al (h.frame.read e _ _ (by rw [loc];exact rd))
  change Path engine os.profile a.b [⟨a.b.entry+1112,4,[(.read,s.sp+88,8)]⟩] s u at r0
  rw [loc] at r0
  have p1 : u.pc = a.b.entry+1116 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst1116 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (pingGateTestLog os.profile a.b) s (inst1116 u) := by
    exact r0.append r1
  have val : reg u 0 = v := value
  rw [inst1116,val] at path
  by_cases take : v = 0
  · have target : u.pc+44 = a.b.entry+1160 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    simp only [if_pos take,target] at path ⊢
    exact ⟨_,path,rfl,val,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u.pc+4 = a.b.entry+1120 := by rw [p1,BitVec.add_assoc];rfl
    simp only [if_neg take,target] at path ⊢
    exact ⟨_,path,rfl,val,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩

end Quic.FramesOut.ARM64
