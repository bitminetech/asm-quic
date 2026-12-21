import Expected.QuicStreamTellARM64ReleaseCall
import Proofs.QuicStreamTellReleaseData
import Proofs.QuicStreamTellARM64ReleaseSites
import Proofs.QuicStreamTellARM64Partial
import Proofs.QuicStreamTellNotify
import Proofs.QuicStreamTellRetained

namespace Quic.StreamTell.ARM64
open Quic.Baseline Quic.StreamTell.Registered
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

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : Arm64.State} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load os.profile} {n count : Nat}

open Quic.HeapAlloc (Heap Block)
open Quic.HeapFree (allocatedBlock)

variable {initial : Bytes} {start : Nat} {rest : Children Arm64.State}
    {rs : RoomLog} {ys : StreamLog} {block : Block}

open Quic.StreamFree (Shape shape advance)

variable {tx : List Nat} {top : Shape}

variable {f : Late}

open Quic.TPRead.Registered (readsImage)
open Quic.StreamFree.Registered (Resources)
open Quic.StreamAdvance.ARM64 (MemoryFrame bytes_address)

variable {deps : Dependencies os.profile}

def destructSetupLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1036,4,[]⟩,
   ⟨b.entry+1040,4,[(.write,cell p b 96,8)]⟩,
   ⟨b.entry+1044,4,[]⟩,
   ⟨b.entry+1048,4,[]⟩]

theorem destructSetupScope (e : Loaded l a) : Scoped os.profile a.b (destructSetupLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1036)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1040)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 96,8)) (g.cellWrite (i := 96) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 1044)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1048)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem setupDestructor (e : Loaded l a) (act : Active a s 1036)
    (bank : Installed os.profile a.b m (bytes s.mem) (staged a)) :
    ∃ t, Path engine os.profile a.b (destructSetupLog os.profile a.b) s t ∧
      Active a t (callOffset .release) ∧
      Installed os.profile a.b m (bytes t.mem) (releaseSlots os.profile a.b (staged a)) ∧
      reg t 0 = a.b.arena ∧
      reg t 1 = cell os.profile a.b (sharedOffset os.profile) := by
  have g := e.geometry
  let u0 := s
  have p0 : u0.pc = a.b.entry+1036 := act.pc
  have r0 := at_inst1036 (s := u0) e act.frame act.live p0
  let u1 := inst1036 u0
  change Path engine os.profile a.b [⟨a.b.entry+1036,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+1040 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have delta : u1.sp+96 = cell os.profile a.b 96 := by rw [show u1.sp = _ from act.sp];rfl
  have wr := g.cellWrite (i := 96) (by cases os <;> decide)
  have value : reg u1 9 = BitVec.ofNat 64 a.b.layout.stream := by
    change reg s 20-reg s 27 = _
    rw [act.stream,act.arena,Buffers.stream];bv_omega
  have al : u1.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    change u1.sp.toNat % 16 = 0
    rw [show u1.sp = _ from act.sp];exact g.fp_aligned
  have access : u1.mem.canWrite (u1.sp+96) 8 = true := act.frame.write e _ _ (by rw [delta];exact wr)
  have r1 := at_inst1040 (s := u1) e act.frame act.live p1 al access
  let u2 := inst1040 u1
  change Path engine os.profile a.b [⟨a.b.entry+1040,4,[(.write,u1.sp+96,8)]⟩] u1 u2 at r1
  rw [delta] at r1
  have p2 : u2.pc = a.b.entry+1044 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  obtain ⟨frame,push⟩ := store_at e act.frame (t := u2) (w := BitVec.ofNat 64 a.b.layout.stream) wr
    (by rw [← delta,← value];rfl)
  have ready := bank.push g (i := 96) (by cases os <;> decide) (by decide)
    (by cases os <;> simp [staged,initialSlots,saved] <;> decide) push
  have r2 := at_inst1044 (s := u2) e frame act.live p2
  let u3 := inst1044 u2
  change Path engine os.profile a.b [⟨a.b.entry+1044,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+1048 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst1048 (s := u3) e frame act.live p3
  let u4 := inst1048 u3
  change Path engine os.profile a.b [⟨a.b.entry+1048,4,[]⟩] u3 u4 at r3
  have p4 : u4.pc = a.b.entry+1052 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  have slot : sharedOffset os.profile = 96 := by cases os <;> rfl
  refine ⟨u4,r0.append (r1.append (r2.append r3)),
    ⟨frame,p4,act.sp,act.arena,act.actions,act.stream,act.connection,
      act.freed,act.live,act.vectors,act.platform⟩,
    ?_,act.arena,?_⟩
  · rw [releaseSlots,slot];exact ready
  · rw [slot];exact delta

end Quic.StreamTell.ARM64
