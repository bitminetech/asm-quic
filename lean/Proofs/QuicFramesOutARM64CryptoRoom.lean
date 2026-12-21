import Proofs.QuicFramesOutARM64CryptoRoomSites

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Arm64
variable {s : Arm64.State} {n : Nat}

def cryptoRoomLog (b : Buffers) : List Event :=
  [⟨b.entry+620,4,[]⟩,
   ⟨b.entry+624,4,[]⟩,
   ⟨b.entry+628,4,[]⟩]

theorem cryptoRoomScope (e : Loaded l a) : Scoped os.profile a.b (cryptoRoomLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 620)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 624)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 628)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem cryptoRoom (e : Loaded l a) (h : Active a s 620 n) (fit : a.b.start + n ≤ 1184) :
    ∃ t, Path engine os.profile a.b (cryptoRoomLog a.b) s t ∧ t.mem = s.mem ∧ reg t 11 = a.b.limit - a.b.atByte n - 11 ∧
      Active a t (if 1184 - (a.b.start + n) ≤ 11 then 952 else 632) n := by
  have p0 : s.pc = a.b.entry + 620 := h.pc
  let u1 := inst620 s
  have r0 := at_inst620 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+620,4,[]⟩] s u1 at r0
  have p1 : u1.pc = a.b.entry + 624 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst624 u1
  have r1 := at_inst624 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+624,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry + 628 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  have r2 := at_inst628 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+628,4,[]⟩] u2 (inst628 u2) at r2
  have path : Path engine os.profile a.b (cryptoRoomLog a.b) s (inst628 u2) :=
    r0.append (r1.append (r2))
  have branch : ConditionHolds .LS u2.pstate = decide (1184 - (a.b.start + n) ≤ 11) := by
    change ConditionHolds .LS (AddWithCarry64 (reg s 22 - reg s 21) (~~~(11#64)) true).2 = _
    rw [Quic.AckFrame.ARM64.cmpLS,h.limit,h.cursor,roomNat fit]; rfl
  rw [inst628,branch] at path
  by_cases chosen : 1184 - (a.b.start + n) ≤ 11
  · have target : u2.pc+324 = a.b.entry+952 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,chosen,if_true,target] at path ⊢
    exact ⟨_,path,rfl,by change reg s 22 - reg s 21 - 11 = _;rw [h.limit,h.cursor],⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u2.pc+4 = a.b.entry+632 := by rw [p2,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,by change reg s 22 - reg s 21 - 11 = _;rw [h.limit,h.cursor],⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩

end Quic.FramesOut.ARM64
