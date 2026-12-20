import Proofs.QuicFramesOutGuard
import Proofs.QuicFramesOutARM64GuardSites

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

def guardWord (b : Buffers) (s : Arm64.State) :=
  s.mem.read64 (b.connection+72)

theorem unsignedCarry (a b : Address) :
    ConditionHolds .CS (AddWithCarry64 a (~~~b) true).2 = decide (b.toNat ≤ a.toNat) := by
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have ha := a.isLt
  have hb := b.isLt
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem unsignedBelow (x y : Address) :
    ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat < y.toNat) := by
  change (!ConditionHolds .CS (AddWithCarry64 x (~~~y) true).2) = _
  rw [unsignedCarry]
  by_cases lt : x.toNat < y.toNat
  · simp [lt,show ¬ y.toNat ≤ x.toNat by omega]
  · simp [lt,show y.toNat ≤ x.toNat by omega]

theorem flagRange {p : Quic.Put24.Contract.Profile} {b : Buffers} (g : Geometry p b) :
    Quic.HeapFree.Registered.inside b.state (b.connection+72) 8 ∧ (b.connection+72).toNat%8 = 0 :=
  ⟨g.connectionRead (i := 72) (by decide),g.connAligned (i := 72) (by decide) (by decide)⟩

def flagCloseLog (b : Buffers) : List Event :=
  [⟨b.entry+256,4,[(.read,b.connection+72,8)]⟩,
   ⟨b.entry+260,4,[]⟩,
   ⟨b.entry+264,4,[]⟩]

theorem flagCloseScope (e : Loaded l a) : Scoped os.profile a.b (flagCloseLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 256)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+72,8)) (show reads os.profile a.b (a.b.connection+72) 8 from .inl (flagRange g).1))) ?_
  refine Scoped.cons (g.observed (d := 260)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 264)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem flagClose (e : Loaded l a) (h : Active a s 256 n) {flags : Address}
    (data : guardWord a.b s = flags) :
    ∃ t, Path engine os.profile a.b (flagCloseLog a.b) s t ∧ t.mem = s.mem ∧ reg t 9 = flags ∧
      Active a t (if flags &&& 512 = 0 then 1160 else 268) n := by
  have p0 : s.pc = a.b.entry + 256 := h.pc
  have value : s.mem.read64 (reg s 19+72) = flags := by
    rw [h.connection]; exact data
  let u1 := inst256 s
  have r0 := at_inst256 (s := s) e h.frame h.live p0
    (h.frame.read e _ _ (by rw [h.connection];exact .inl (flagRange e.geometry).1))
  change Path engine os.profile a.b [⟨a.b.entry+256,4,[(.read,reg s 19+72,8)]⟩] s u1 at r0
  rw [h.connection] at r0
  have p1 : u1.pc = a.b.entry + 260 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst260 u1
  have r1 := at_inst260 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+260,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry + 264 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  have r2 := at_inst264 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+264,4,[]⟩] u2 (inst264 u2) at r2
  have path : Path engine os.profile a.b (flagCloseLog a.b) s (inst264 u2) :=
    r0.append (r1.append (r2))
  have branch : ConditionHolds .EQ u2.pstate = decide (flags &&& 512 = 0) := by
    change (((s.mem.read64 (reg s 19+72) &&& 512) == 0)) = _
    rw [value]
    apply Bool.eq_iff_iff.mpr
    simp
  rw [inst264,branch] at path
  by_cases chosen : flags &&& 512 = 0
  · have target : u2.pc+896 = a.b.entry+1160 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,chosen,if_true,target] at path ⊢
    exact ⟨_,path,rfl,value,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u2.pc+4 = a.b.entry+268 := by rw [p2,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,value,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩

def roomCloseLog (b : Buffers) : List Event :=
  [⟨b.entry+268,4,[]⟩,
   ⟨b.entry+272,4,[]⟩,
   ⟨b.entry+276,4,[]⟩]

theorem roomCloseScope (e : Loaded l a) : Scoped os.profile a.b (roomCloseLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 268)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 272)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 276)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem roomClose (e : Loaded l a) (h : Active a s 268 n) (fit : a.b.start + n ≤ 1184) :
    ∃ t, Path engine os.profile a.b (roomCloseLog a.b) s t ∧ t.mem = s.mem ∧ reg t 9 = reg s 9 ∧
      Active a t (if 1184 - (a.b.start + n) < 24 then 1160 else 280) n := by
  have p0 : s.pc = a.b.entry + 268 := h.pc
  let u1 := inst268 s
  have r0 := at_inst268 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+268,4,[]⟩] s u1 at r0
  have p1 : u1.pc = a.b.entry + 272 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst272 u1
  have r1 := at_inst272 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+272,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry + 276 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  have r2 := at_inst276 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+276,4,[]⟩] u2 (inst276 u2) at r2
  have path : Path engine os.profile a.b (roomCloseLog a.b) s (inst276 u2) :=
    r0.append (r1.append (r2))
  have branch : ConditionHolds .CC u2.pstate = decide (1184 - (a.b.start + n) < 24) := by
    change ConditionHolds .CC (AddWithCarry64 (reg s 22 - reg s 21) (~~~(24#64)) true).2 = _
    rw [unsignedBelow,h.limit,h.cursor,roomNat fit]; rfl
  rw [inst276,branch] at path
  by_cases chosen : 1184 - (a.b.start + n) < 24
  · have target : u2.pc+884 = a.b.entry+1160 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,chosen,if_true,target] at path ⊢
    exact ⟨_,path,rfl,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u2.pc+4 = a.b.entry+280 := by rw [p2,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩

end Quic.FramesOut.ARM64
