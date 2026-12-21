import Proofs.QuicFramesOutARM64PingFlags
import Proofs.QuicFramesOutCryptoPlan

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

variable {q : Quic.FramesOut.State}


open Quic.StreamFree.Registered (written)
variable {t : Arm64.State}

def pingPendingLog (b : Buffers) : List Event :=
  [⟨b.entry+1060,4,[(.read,b.connection+72,8)]⟩,
   ⟨b.entry+1064,4,[]⟩,
   ⟨b.entry+1068,4,[]⟩]

theorem pingPendingScope (e : Loaded l a) : Scoped os.profile a.b (pingPendingLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1060)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+72,8)) (show reads os.profile a.b (a.b.connection+72) 8 from .inl (flagRange g).1))) ?_
  refine Scoped.cons (g.observed (d := 1064)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1068)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem pingPending (e : Loaded l a) (h : Active a s 1060 n) {flags : Address}
    (data : guardWord a.b s = flags) :
    ∃ t, Path engine os.profile a.b (pingPendingLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if flags &&& 8192 = 0 then 1160 else 1072) n := by
  have p0 : s.pc = a.b.entry + 1060 := h.pc
  have value : s.mem.read64 (reg s 19+72) = flags := by
    rw [h.connection]; exact data
  let u1 := inst1060 s
  have r0 := at_inst1060 (s := s) e h.frame h.live p0
    (h.frame.read e _ _ (by rw [h.connection];exact .inl (flagRange e.geometry).1))
  change Path engine os.profile a.b [⟨a.b.entry+1060,4,[(.read,reg s 19+72,8)]⟩] s u1 at r0
  rw [h.connection] at r0
  have p1 : u1.pc = a.b.entry + 1064 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst1064 u1
  have r1 := at_inst1064 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+1064,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry + 1068 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  have r2 := at_inst1068 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+1068,4,[]⟩] u2 (inst1068 u2) at r2
  have path : Path engine os.profile a.b (pingPendingLog a.b) s (inst1068 u2) :=
    r0.append (r1.append (r2))
  have branch : ConditionHolds .EQ u2.pstate = decide (flags &&& 8192 = 0) := by
    change (((s.mem.read64 (reg s 19+72) &&& 8192) == 0)) = _
    rw [value]
    apply Bool.eq_iff_iff.mpr
    simp
  rw [inst1068,branch] at path
  by_cases chosen : flags &&& 8192 = 0
  · have target : u2.pc+92 = a.b.entry+1160 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,chosen,if_true,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u2.pc+4 = a.b.entry+1072 := by rw [p2,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩

def pingRoomLog (b : Buffers) : List Event :=
  [⟨b.entry+1072,4,[]⟩,
   ⟨b.entry+1076,4,[]⟩]

theorem pingRoomScope (e : Loaded l a) : Scoped os.profile a.b (pingRoomLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1072)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1076)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem pingRoom (e : Loaded l a) (h : Active a s 1072 n) (fit : a.b.start + n ≤ 1184) :
    ∃ t, Path engine os.profile a.b (pingRoomLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if 1184 ≤ a.b.start+n then 1160 else 1080) n := by
  have eq : a.b.limit.toNat ≤ (a.b.atByte n).toNat ↔ 1184 ≤ a.b.start+n := by
    rw [e.geometry.limitNat,e.geometry.atByteNat fit];omega
  have p0 : s.pc = a.b.entry+1072 := h.pc
  let u1 := inst1072 s
  have r0 := at_inst1072 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+1072,4,[]⟩] s u1 at r0
  have p1 : u1.pc = a.b.entry+1076 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1076 (s := u1) e h.frame h.live p1
  have run : Path engine os.profile a.b (pingRoomLog a.b) s (inst1076 u1) := by
    exact r0.append r1
  have cond : ConditionHolds .CS u1.pstate = decide (1184 ≤ a.b.start+n) := by
    change ConditionHolds .CS (AddWithCarry64 (reg s 21) (~~~(reg s 22)) true).2 = _
    rw [unsignedCarry,h.cursor,h.limit]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq];exact eq)
  rw [inst1076,cond] at run
  by_cases empty : 1184 ≤ a.b.start+n
  · have target : u1.pc+84 = a.b.entry+1160 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_pos empty,target] at run ⊢
    exact ⟨_,run,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u1.pc+4 = a.b.entry+1080 := by rw [p1,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg empty,target] at run ⊢
    exact ⟨_,run,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩

end Quic.FramesOut.ARM64
