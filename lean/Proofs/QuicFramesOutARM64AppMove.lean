import Proofs.QuicFramesOutARM64AppSites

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

def appMoveLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1020,4,[(.read,cell p b 32,8)]⟩,
   ⟨b.entry+1024,4,[]⟩]

theorem appMoveScope (e : Loaded l a) : Scoped os.profile a.b (appMoveLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1020)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 32,8)) (.inr (.inr (.inr (subinside (Geometry.scratchStack _ _) (g.frameWord (off := 32) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 1024)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem appMove (e : Loaded l a) (h : Active a s 1020 n) {d : Nat}
    (answer : (wordAt (bytes s.mem) (scratchAt os.profile a.b 32)).toNat = d) :
    ∃ t, Path engine os.profile a.b (appMoveLog os.profile a.b) s t ∧ t.mem = s.mem ∧
      Active a t 1028 (n+d) := by
  let v := BitVec.ofNat 64 d
  have val : wordAt (bytes s.mem) (scratchAt os.profile a.b 32) = v := by
    simp [v,← answer]
  have cursor : a.b.atByte n + v = a.b.atByte (n+d) := atByte_add a.b n d
  have g := e.geometry
  have addr : scratchAt os.profile a.b 32 = cell os.profile a.b 32 := by cases os <;> rfl
  have loc : s.sp+32 = cell os.profile a.b 32 := by
    rw [h.sp];rfl
  have value : s.mem.read64 (s.sp+32) = v := by
    rw [loc,← addr,Quic.TPWrite.ARM64.read_word _ _ (subvalid g.scratch g.appOut),val]
  let u := inst1020 s
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  have rd : reads os.profile a.b (cell os.profile a.b 32) 8 :=
    .inr (.inr (.inr (subinside (Geometry.scratchStack _ _)
      (g.frameWord (off := 32) (by cases os <;> decide) (by decide)))))
  have r0 := at_inst1020 e h.frame h.live h.pc al (h.frame.read e _ _ (by rw [loc];exact rd))
  change Path engine os.profile a.b [⟨a.b.entry+1020,4,[(.read,s.sp+32,8)]⟩] s u at r0
  rw [loc] at r0
  have p1 : u.pc = a.b.entry+1024 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst1024 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (appMoveLog os.profile a.b) s (inst1024 u) := by
    exact r0.append r1
  have pc : (inst1024 u).pc = a.b.entry+1028 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have advance : reg (inst1024 u) 21 = a.b.atByte (n+d) := by
    change reg s 21+s.mem.read64 (s.sp+32) = _
    rw [h.cursor,value,cursor]
  exact ⟨_,path,rfl,⟨h.frame,pc,h.sp,h.arena,h.packet,h.connection,advance,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩

end Quic.FramesOut.ARM64
