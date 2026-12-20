import Proofs.QuicAppFramesARM64GuardSites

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
  ⟨g.connectionRead (i := 72) (by decide),g.connectionAligned (d := 72) (by decide) (by decide)⟩

def flagDoneLog (b : Buffers) : List Event :=
  [⟨b.entry+80,4,[(.read,b.connection+72,8)]⟩,
   ⟨b.entry+84,4,[]⟩,
   ⟨b.entry+88,4,[]⟩]

theorem flagDoneScope (e : Loaded l a) : Scoped os.profile a.b (flagDoneLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 80)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+72,8)) (show reads os.profile a.b (a.b.connection+72) 8 from .inl (flagRange g).1))) ?_
  refine Scoped.cons (g.observed (d := 84)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 88)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem flagDone (e : Loaded l a) (h : Active a s 80 n) {flags : Address}
    (data : guardWord a.b s = flags) :
    ∃ t, Path engine os.profile a.b (flagDoneLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if flags &&& 64 = 0 then 188 else 92) n := by
  have p0 : s.pc = a.b.entry + 80 := h.pc
  have value : s.mem.read64 (reg s 19+72) = flags := by
    rw [h.connection]; exact data
  let u1 := inst80 s
  have r0 := at_inst80 (s := s) e h.frame h.live p0
    (h.frame.read e _ _ (by rw [h.connection];exact .inl (flagRange e.geometry).1))
  change Path engine os.profile a.b [⟨a.b.entry+80,4,[(.read,reg s 19+72,8)]⟩] s u1 at r0
  rw [h.connection] at r0
  have p1 : u1.pc = a.b.entry + 84 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst84 u1
  have r1 := at_inst84 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+84,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry + 88 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  have r2 := at_inst88 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+88,4,[]⟩] u2 (inst88 u2) at r2
  have path : Path engine os.profile a.b (flagDoneLog a.b) s (inst88 u2) :=
    r0.append (r1.append (r2))
  have branch : ConditionHolds .EQ u2.pstate = decide (flags &&& 64 = 0) := by
    change (((s.mem.read64 (reg s 19+72) &&& 64) == 0)) = _
    rw [value]
    apply Bool.eq_iff_iff.mpr
    simp
  rw [inst88,branch] at path
  by_cases chosen : flags &&& 64 = 0
  · have target : u2.pc+100 = a.b.entry+188 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_pos chosen,chosen,if_true,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u2.pc+4 = a.b.entry+92 := by rw [p2,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩⟩

def flagResponseLog (b : Buffers) : List Event :=
  [⟨b.entry+188,4,[(.read,b.connection+72,8)]⟩,
   ⟨b.entry+192,4,[]⟩,
   ⟨b.entry+196,4,[]⟩]

theorem flagResponseScope (e : Loaded l a) : Scoped os.profile a.b (flagResponseLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 188)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+72,8)) (show reads os.profile a.b (a.b.connection+72) 8 from .inl (flagRange g).1))) ?_
  refine Scoped.cons (g.observed (d := 192)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 196)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem flagResponse (e : Loaded l a) (h : Active a s 188 n) {flags : Address}
    (data : guardWord a.b s = flags) :
    ∃ t, Path engine os.profile a.b (flagResponseLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if flags &&& 16384 = 0 then 288 else 200) n := by
  have p0 : s.pc = a.b.entry + 188 := h.pc
  have value : s.mem.read64 (reg s 19+72) = flags := by
    rw [h.connection]; exact data
  let u1 := inst188 s
  have r0 := at_inst188 (s := s) e h.frame h.live p0
    (h.frame.read e _ _ (by rw [h.connection];exact .inl (flagRange e.geometry).1))
  change Path engine os.profile a.b [⟨a.b.entry+188,4,[(.read,reg s 19+72,8)]⟩] s u1 at r0
  rw [h.connection] at r0
  have p1 : u1.pc = a.b.entry + 192 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst192 u1
  have r1 := at_inst192 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+192,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry + 196 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  have r2 := at_inst196 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+196,4,[]⟩] u2 (inst196 u2) at r2
  have path : Path engine os.profile a.b (flagResponseLog a.b) s (inst196 u2) :=
    r0.append (r1.append (r2))
  have branch : ConditionHolds .EQ u2.pstate = decide (flags &&& 16384 = 0) := by
    change (((s.mem.read64 (reg s 19+72) &&& 16384) == 0)) = _
    rw [value]
    apply Bool.eq_iff_iff.mpr
    simp
  rw [inst196,branch] at path
  by_cases chosen : flags &&& 16384 = 0
  · have target : u2.pc+92 = a.b.entry+288 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_pos chosen,chosen,if_true,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u2.pc+4 = a.b.entry+200 := by rw [p2,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩⟩

def roomResponseLog (b : Buffers) : List Event :=
  [⟨b.entry+200,4,[]⟩,
   ⟨b.entry+204,4,[]⟩,
   ⟨b.entry+208,4,[]⟩]

theorem roomResponseScope (e : Loaded l a) : Scoped os.profile a.b (roomResponseLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 200)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 204)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 208)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem roomResponse (e : Loaded l a) (h : Active a s 200 n) (fit : n ≤ a.b.q.room) :
    ∃ t, Path engine os.profile a.b (roomResponseLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if a.b.q.room - n < 9 then 288 else 212) n := by
  have p0 : s.pc = a.b.entry + 200 := h.pc
  let u1 := inst200 s
  have r0 := at_inst200 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+200,4,[]⟩] s u1 at r0
  have p1 : u1.pc = a.b.entry + 204 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst204 u1
  have r1 := at_inst204 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+204,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry + 208 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  have r2 := at_inst208 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+208,4,[]⟩] u2 (inst208 u2) at r2
  have path : Path engine os.profile a.b (roomResponseLog a.b) s (inst208 u2) :=
    r0.append (r1.append (r2))
  have branch : ConditionHolds .CC u2.pstate = decide (a.b.q.room - n < 9) := by
    change ConditionHolds .CC (AddWithCarry64 (reg s 22 - reg s 21) (~~~(9#64)) true).2 = _
    rw [unsignedBelow,h.limit,h.cursor,roomNat fit]; rfl
  rw [inst208,branch] at path
  by_cases chosen : a.b.q.room - n < 9
  · have target : u2.pc+80 = a.b.entry+288 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_pos chosen,chosen,if_true,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u2.pc+4 = a.b.entry+212 := by rw [p2,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩⟩

def roomRetireLog (b : Buffers) : List Event :=
  [⟨b.entry+300,4,[]⟩,
   ⟨b.entry+304,4,[]⟩,
   ⟨b.entry+308,4,[]⟩]

theorem roomRetireScope (e : Loaded l a) : Scoped os.profile a.b (roomRetireLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 300)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 304)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 308)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem roomRetire (e : Loaded l a) (h : Active a s 300 n) (fit : n ≤ a.b.q.room) :
    ∃ t, Path engine os.profile a.b (roomRetireLog a.b) s t ∧ t.mem = s.mem ∧ reg t 24 = reg s 24 ∧
      Active a t (if a.b.q.room - n < 9 then 444 else 312) n := by
  have p0 : s.pc = a.b.entry + 300 := h.pc
  let u1 := inst300 s
  have r0 := at_inst300 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+300,4,[]⟩] s u1 at r0
  have p1 : u1.pc = a.b.entry + 304 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst304 u1
  have r1 := at_inst304 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+304,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry + 308 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  have r2 := at_inst308 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+308,4,[]⟩] u2 (inst308 u2) at r2
  have path : Path engine os.profile a.b (roomRetireLog a.b) s (inst308 u2) :=
    r0.append (r1.append (r2))
  have branch : ConditionHolds .CC u2.pstate = decide (a.b.q.room - n < 9) := by
    change ConditionHolds .CC (AddWithCarry64 (reg s 22 - reg s 21) (~~~(9#64)) true).2 = _
    rw [unsignedBelow,h.limit,h.cursor,roomNat fit]; rfl
  rw [inst308,branch] at path
  by_cases chosen : a.b.q.room - n < 9
  · have target : u2.pc+136 = a.b.entry+444 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_pos chosen,chosen,if_true,target] at path ⊢
    exact ⟨_,path,rfl,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u2.pc+4 = a.b.entry+312 := by rw [p2,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩⟩

def flagDataLog (b : Buffers) : List Event :=
  [⟨b.entry+444,4,[(.read,b.connection+72,8)]⟩,
   ⟨b.entry+448,4,[]⟩,
   ⟨b.entry+452,4,[]⟩]

theorem flagDataScope (e : Loaded l a) : Scoped os.profile a.b (flagDataLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 444)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+72,8)) (show reads os.profile a.b (a.b.connection+72) 8 from .inl (flagRange g).1))) ?_
  refine Scoped.cons (g.observed (d := 448)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 452)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem flagData (e : Loaded l a) (h : Active a s 444 n) {flags : Address}
    (data : guardWord a.b s = flags) :
    ∃ t, Path engine os.profile a.b (flagDataLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if flags &&& 128 = 0 then 604 else 456) n := by
  have p0 : s.pc = a.b.entry + 444 := h.pc
  have value : s.mem.read64 (reg s 19+72) = flags := by
    rw [h.connection]; exact data
  let u1 := inst444 s
  have r0 := at_inst444 (s := s) e h.frame h.live p0
    (h.frame.read e _ _ (by rw [h.connection];exact .inl (flagRange e.geometry).1))
  change Path engine os.profile a.b [⟨a.b.entry+444,4,[(.read,reg s 19+72,8)]⟩] s u1 at r0
  rw [h.connection] at r0
  have p1 : u1.pc = a.b.entry + 448 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst448 u1
  have r1 := at_inst448 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+448,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry + 452 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  have r2 := at_inst452 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+452,4,[]⟩] u2 (inst452 u2) at r2
  have path : Path engine os.profile a.b (flagDataLog a.b) s (inst452 u2) :=
    r0.append (r1.append (r2))
  have branch : ConditionHolds .EQ u2.pstate = decide (flags &&& 128 = 0) := by
    change (((s.mem.read64 (reg s 19+72) &&& 128) == 0)) = _
    rw [value]
    apply Bool.eq_iff_iff.mpr
    simp
  rw [inst452,branch] at path
  by_cases chosen : flags &&& 128 = 0
  · have target : u2.pc+152 = a.b.entry+604 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_pos chosen,chosen,if_true,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u2.pc+4 = a.b.entry+456 := by rw [p2,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩⟩

def roomDataLog (b : Buffers) : List Event :=
  [⟨b.entry+456,4,[]⟩,
   ⟨b.entry+460,4,[]⟩,
   ⟨b.entry+464,4,[]⟩]

theorem roomDataScope (e : Loaded l a) : Scoped os.profile a.b (roomDataLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 456)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 460)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 464)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem roomData (e : Loaded l a) (h : Active a s 456 n) (fit : n ≤ a.b.q.room) :
    ∃ t, Path engine os.profile a.b (roomDataLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if a.b.q.room - n < 9 then 604 else 468) n := by
  have p0 : s.pc = a.b.entry + 456 := h.pc
  let u1 := inst456 s
  have r0 := at_inst456 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+456,4,[]⟩] s u1 at r0
  have p1 : u1.pc = a.b.entry + 460 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst460 u1
  have r1 := at_inst460 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+460,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry + 464 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  have r2 := at_inst464 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+464,4,[]⟩] u2 (inst464 u2) at r2
  have path : Path engine os.profile a.b (roomDataLog a.b) s (inst464 u2) :=
    r0.append (r1.append (r2))
  have branch : ConditionHolds .CC u2.pstate = decide (a.b.q.room - n < 9) := by
    change ConditionHolds .CC (AddWithCarry64 (reg s 22 - reg s 21) (~~~(9#64)) true).2 = _
    rw [unsignedBelow,h.limit,h.cursor,roomNat fit]; rfl
  rw [inst464,branch] at path
  by_cases chosen : a.b.q.room - n < 9
  · have target : u2.pc+140 = a.b.entry+604 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_pos chosen,chosen,if_true,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u2.pc+4 = a.b.entry+468 := by rw [p2,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩⟩

def flagStreamsLog (b : Buffers) : List Event :=
  [⟨b.entry+604,4,[(.read,b.connection+72,8)]⟩,
   ⟨b.entry+608,4,[]⟩,
   ⟨b.entry+612,4,[]⟩]

theorem flagStreamsScope (e : Loaded l a) : Scoped os.profile a.b (flagStreamsLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 604)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+72,8)) (show reads os.profile a.b (a.b.connection+72) 8 from .inl (flagRange g).1))) ?_
  refine Scoped.cons (g.observed (d := 608)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 612)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem flagStreams (e : Loaded l a) (h : Active a s 604 n) {flags : Address}
    (data : guardWord a.b s = flags) :
    ∃ t, Path engine os.profile a.b (flagStreamsLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if flags &&& 256 = 0 then 764 else 616) n := by
  have p0 : s.pc = a.b.entry + 604 := h.pc
  have value : s.mem.read64 (reg s 19+72) = flags := by
    rw [h.connection]; exact data
  let u1 := inst604 s
  have r0 := at_inst604 (s := s) e h.frame h.live p0
    (h.frame.read e _ _ (by rw [h.connection];exact .inl (flagRange e.geometry).1))
  change Path engine os.profile a.b [⟨a.b.entry+604,4,[(.read,reg s 19+72,8)]⟩] s u1 at r0
  rw [h.connection] at r0
  have p1 : u1.pc = a.b.entry + 608 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst608 u1
  have r1 := at_inst608 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+608,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry + 612 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  have r2 := at_inst612 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+612,4,[]⟩] u2 (inst612 u2) at r2
  have path : Path engine os.profile a.b (flagStreamsLog a.b) s (inst612 u2) :=
    r0.append (r1.append (r2))
  have branch : ConditionHolds .EQ u2.pstate = decide (flags &&& 256 = 0) := by
    change (((s.mem.read64 (reg s 19+72) &&& 256) == 0)) = _
    rw [value]
    apply Bool.eq_iff_iff.mpr
    simp
  rw [inst612,branch] at path
  by_cases chosen : flags &&& 256 = 0
  · have target : u2.pc+152 = a.b.entry+764 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_pos chosen,chosen,if_true,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u2.pc+4 = a.b.entry+616 := by rw [p2,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩⟩

def roomStreamsLog (b : Buffers) : List Event :=
  [⟨b.entry+616,4,[]⟩,
   ⟨b.entry+620,4,[]⟩,
   ⟨b.entry+624,4,[]⟩]

theorem roomStreamsScope (e : Loaded l a) : Scoped os.profile a.b (roomStreamsLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 616)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 620)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 624)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem roomStreams (e : Loaded l a) (h : Active a s 616 n) (fit : n ≤ a.b.q.room) :
    ∃ t, Path engine os.profile a.b (roomStreamsLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if a.b.q.room - n < 9 then 764 else 628) n := by
  have p0 : s.pc = a.b.entry + 616 := h.pc
  let u1 := inst616 s
  have r0 := at_inst616 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+616,4,[]⟩] s u1 at r0
  have p1 : u1.pc = a.b.entry + 620 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst620 u1
  have r1 := at_inst620 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+620,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry + 624 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  have r2 := at_inst624 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+624,4,[]⟩] u2 (inst624 u2) at r2
  have path : Path engine os.profile a.b (roomStreamsLog a.b) s (inst624 u2) :=
    r0.append (r1.append (r2))
  have branch : ConditionHolds .CC u2.pstate = decide (a.b.q.room - n < 9) := by
    change ConditionHolds .CC (AddWithCarry64 (reg s 22 - reg s 21) (~~~(9#64)) true).2 = _
    rw [unsignedBelow,h.limit,h.cursor,roomNat fit]; rfl
  rw [inst624,branch] at path
  by_cases chosen : a.b.q.room - n < 9
  · have target : u2.pc+140 = a.b.entry+764 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_pos chosen,chosen,if_true,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u2.pc+4 = a.b.entry+628 := by rw [p2,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩⟩

end Quic.AppFrames.ARM64
