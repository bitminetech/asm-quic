import Proofs.QuicAppFramesARM64RoomDone

namespace Quic.AppFrames.ARM64
open Quic.Baseline Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Arm64
variable {s : Arm64.State} {n : Nat}

theorem pendingTest (x : Address) :
    ConditionHolds .EQ (AddWithCarry64 x 1 false).2 = decide (x = -1) := by
  change (((0#65 + (1#65 + x.setWidth 65)).setWidth 64) == 0#64) = _
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,decide_eq_true_eq,← BitVec.toNat_inj,BitVec.toNat_add,
    BitVec.toNat_setWidth,BitVec.toNat_neg,BitVec.toNat_ofNat,BitVec.toNat_one,BitVec.toNat_zero,
    show (1 : BitVec 64).toNat = 1 by rfl]
  omega

def flagRetireLog (b : Buffers) : List Event :=
  [⟨b.entry+288,4,[(.read,b.connection+224,8)]⟩,
   ⟨b.entry+292,4,[]⟩,
   ⟨b.entry+296,4,[]⟩]

theorem flagRetireScope (e : Loaded l a) : Scoped os.profile a.b (flagRetireLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 288)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+224,8)) (show reads os.profile a.b (a.b.connection+224) 8 from .inl (g.connectionRead (i := 224) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 292)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 296)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem flagRetire (e : Loaded l a) (h : Active a s 288 n) {flags : Address}
    (data : s.mem.read64 (a.b.connection+224) = flags) :
    ∃ t, Path engine os.profile a.b (flagRetireLog a.b) s t ∧ t.mem = s.mem ∧ reg t 24 = flags ∧
      Active a t (if flags = 0xffffffffffffffff then 444 else 300) n := by
  have p0 : s.pc = a.b.entry + 288 := h.pc
  have value : s.mem.read64 (reg s 19+224) = flags := by
    rw [h.connection]; exact data
  let u1 := inst288 s
  have r0 := at_inst288 (s := s) e h.frame h.live p0
    (h.frame.read e _ _ (by rw [h.connection];exact .inl (e.geometry.connectionRead (i := 224) (by decide))))
  change Path engine os.profile a.b [⟨a.b.entry+288,4,[(.read,reg s 19+224,8)]⟩] s u1 at r0
  rw [h.connection] at r0
  have p1 : u1.pc = a.b.entry + 292 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst292 u1
  have r1 := at_inst292 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+292,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry + 296 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  have r2 := at_inst296 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+296,4,[]⟩] u2 (inst296 u2) at r2
  have path : Path engine os.profile a.b (flagRetireLog a.b) s (inst296 u2) :=
    r0.append (r1.append (r2))
  have branch : ConditionHolds .EQ u2.pstate = decide (flags = 0xffffffffffffffff) := by
    change ConditionHolds .EQ (AddWithCarry64 (s.mem.read64 (reg s 19+224)) 1 false).2 = _
    rw [value,pendingTest];rfl
  rw [inst296,branch] at path
  by_cases chosen : flags = 0xffffffffffffffff
  · have target : u2.pc+148 = a.b.entry+444 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_pos chosen,if_true,target] at path ⊢
    exact ⟨_,path,rfl,value,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u2.pc+4 = a.b.entry+300 := by rw [p2,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,value,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩⟩

end Quic.AppFrames.ARM64
