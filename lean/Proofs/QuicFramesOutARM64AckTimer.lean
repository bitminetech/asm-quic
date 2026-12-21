import Proofs.QuicFramesOutARM64AckCount
import Proofs.QuicFramesOutWord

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

def ackTimerLog (b : Buffers) : List Event :=
  [⟨b.entry+124,4,[(.read,b.sprec+48,8)]⟩,
   ⟨b.entry+128,4,[(.read,b.arena+208,8)]⟩,
   ⟨b.entry+132,4,[]⟩,
   ⟨b.entry+136,4,[]⟩]

theorem ackTimerScope (e : Loaded l a) : Scoped os.profile a.b (ackTimerLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 124)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.sprec+48,8)) (show reads os.profile a.b (a.b.sprec+48) 8 from .inl (g.spaceRead (i := 48) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 128)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.arena+208,8)) (show reads os.profile a.b (a.b.arena+208) 8 from .inl g.clockRead))) ?_
  refine Scoped.cons (g.observed (d := 132)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 136)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem ackTimer (e : Loaded l a) (start : Opened a s 124) :
    ∃ t, Path engine os.profile a.b (ackTimerLog a.b) s t ∧
      Opened a t (if a.b.ackAt.toNat ≤ a.b.now then 176 else 140) := by
  have g := e.geometry
  have h := start.1
  have data := start.ackData e
  have p0 : s.pc = a.b.entry+124 := h.pc
  let u1 := inst124 s
  have r0 := at_inst124 (s := s) e h.frame h.live p0 (h.frame.read e _ _ (by change reads os.profile a.b (reg s 26+48) 8;rw [h.sprec];exact .inl (g.spaceRead (i := 48) (by decide))))
  change Path engine os.profile a.b [⟨a.b.entry+124,4,[(.read,reg s 26+48,8)]⟩] s u1 at r0
  rw [h.sprec] at r0
  have p1 : u1.pc = a.b.entry+128 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst128 u1
  have r1 := at_inst128 (s := u1) e h.frame h.live p1 (h.frame.read e _ _ (by change reads os.profile a.b (reg s 27+208) 8;rw [h.arena];exact .inl g.clockRead))
  change Path engine os.profile a.b [⟨a.b.entry+128,4,[(.read,reg s 27+208,8)]⟩] u1 u2 at r1
  rw [h.arena] at r1
  have p2 : u2.pc = a.b.entry+132 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst132 u2
  have r2 := at_inst132 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+132,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+136 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst136 (s := u3) e h.frame h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+136,4,[]⟩] u3 (inst136 u3) at r3
  have run : Path engine os.profile a.b (ackTimerLog a.b) s (inst136 u3) :=
    r0.append (r1.append (r2.append (r3)))
  have cond : ConditionHolds .CS u3.pstate = decide (a.b.ackAt.toNat ≤ a.b.now) := by
    change ConditionHolds .CS (AddWithCarry64 (s.mem.read64 (reg s 27+208)) (~~~(s.mem.read64 (reg s 26+48))) true).2 = _
    rw [unsignedCarry,h.arena,h.sprec,data.now,data.deadline,BitVec.toNat_ofNat,Nat.mod_eq_of_lt g.now]
    rfl
  rw [inst136,cond] at run
  by_cases late : a.b.ackAt.toNat ≤ a.b.now
  · have target : u3.pc+40 = a.b.entry+176 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_pos late,target] at run ⊢
    exact ⟨_,run,⟨⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩,start.2⟩⟩
  · have target : u3.pc+4 = a.b.entry+140 := by rw [p3,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg late,target] at run ⊢
    exact ⟨_,run,⟨⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩,start.2⟩⟩

end Quic.FramesOut.ARM64
