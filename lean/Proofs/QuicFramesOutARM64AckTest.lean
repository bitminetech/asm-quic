import Proofs.QuicFramesOutARM64AckResetSites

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

def ackTestLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+212,4,[(.read,cell p b 24,8)]⟩,
   ⟨b.entry+216,4,[]⟩]

theorem ackTestScope (e : Loaded l a) : Scoped os.profile a.b (ackTestLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 212)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 24,8)) (.inr (.inr (.inr (subinside (Geometry.scratchStack _ _) (g.frameWord (off := 24) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 216)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem ackTest (e : Loaded l a) (h : Active a s 212 n) {v : Address}
    (answer : wordAt (bytes s.mem) (scratchAt os.profile a.b 24) = v) :
    ∃ t, Path engine os.profile a.b (ackTestLog os.profile a.b) s t ∧ t.mem = s.mem ∧ reg t 9 = v ∧
      Active a t (if v = 0 then 564 else 220) n := by
  have g := e.geometry
  have addr : scratchAt os.profile a.b 24 = cell os.profile a.b 24 := by cases os <;> rfl
  have loc : s.sp+24 = cell os.profile a.b 24 := by
    rw [h.sp];rfl
  have value : s.mem.read64 (s.sp+24) = v := by
    rw [loc,← addr,Quic.TPWrite.ARM64.read_word _ _ (subvalid g.scratch g.ackOut),answer]
  let u := inst212 s
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  have rd : reads os.profile a.b (cell os.profile a.b 24) 8 :=
    .inr (.inr (.inr (subinside (Geometry.scratchStack _ _)
      (g.frameWord (off := 24) (by cases os <;> decide) (by decide)))))
  have r0 := at_inst212 e h.frame h.live h.pc al (h.frame.read e _ _ (by rw [loc];exact rd))
  change Path engine os.profile a.b [⟨a.b.entry+212,4,[(.read,s.sp+24,8)]⟩] s u at r0
  rw [loc] at r0
  have p1 : u.pc = a.b.entry+216 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst216 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (ackTestLog os.profile a.b) s (inst216 u) := by
    exact r0.append r1
  have val : reg u 9 = v := value
  rw [inst216,val] at path
  by_cases take : v = 0
  · have target : u.pc+348 = a.b.entry+564 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    simp only [if_pos take,target] at path ⊢
    exact ⟨_,path,rfl,val,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u.pc+4 = a.b.entry+220 := by rw [p1,BitVec.add_assoc];rfl
    simp only [if_neg take,target] at path ⊢
    exact ⟨_,path,rfl,val,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩

end Quic.FramesOut.ARM64
