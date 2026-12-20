import Proofs.QuicStreamOutARM64Active

namespace Quic.StreamOut.ARM64
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Arm64
variable {s : Arm64.State} {n : Nat}

def flagResetLog (b : Buffers) : List Event :=
  [⟨b.entry+112,4,[(.read,b.stream+48,8)]⟩,
   ⟨b.entry+116,4,[]⟩,
   ⟨b.entry+120,4,[]⟩]

theorem flagResetScope (e : Loaded l a) : Scoped os.profile a.b (flagResetLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 112)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+48,8)) (show reads os.profile a.b (a.b.stream+48) 8 from .inl g.flagRange.1))) ?_
  refine Scoped.cons (g.observed (d := 116)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 120)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem flagReset (e : Loaded l a) (h : Active a s 112 n) {flags : Address}
    (data : guardWord a.b s = flags) :
    ∃ t, Path engine os.profile a.b (flagResetLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if flags &&& 512 = 0 then 376 else 124) n := by
  have p0 : s.pc = a.b.entry + 112 := h.pc
  have value : s.mem.read64 (reg s 20+48) = flags := by
    rw [h.stream]; exact data
  let u1 := inst112 s
  have r0 := at_inst112 (s := s) e h.frame h.live p0
    (h.frame.read e _ _ (by rw [h.stream];exact .inl e.geometry.flagRange.1))
  change Path engine os.profile a.b [⟨a.b.entry+112,4,[(.read,reg s 20+48,8)]⟩] s u1 at r0
  rw [h.stream] at r0
  have p1 : u1.pc = a.b.entry + 116 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst116 u1
  have r1 := at_inst116 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+116,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry + 120 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  have r2 := at_inst120 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+120,4,[]⟩] u2 (inst120 u2) at r2
  have path : Path engine os.profile a.b (flagResetLog a.b) s (inst120 u2) :=
    r0.append (r1.append (r2))
  have branch : ConditionHolds .EQ u2.pstate = decide (flags &&& 512 = 0) := by
    change (((s.mem.read64 (reg s 20+48) &&& 512) == 0)) = _
    rw [value]
    apply Bool.eq_iff_iff.mpr
    simp
  rw [inst120,branch] at path
  by_cases chosen : flags &&& 512 = 0
  · have target : u2.pc+256 = a.b.entry+376 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_pos chosen,chosen,if_true,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u2.pc+4 = a.b.entry+124 := by rw [p2,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩⟩

def roomResetLog (b : Buffers) : List Event :=
  [⟨b.entry+124,4,[]⟩,
   ⟨b.entry+128,4,[]⟩,
   ⟨b.entry+132,4,[]⟩]

theorem roomResetScope (e : Loaded l a) : Scoped os.profile a.b (roomResetLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 124)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 128)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 132)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem roomReset (e : Loaded l a) (h : Active a s 124 n) (fit : n ≤ a.b.q.room) :
    ∃ t, Path engine os.profile a.b (roomResetLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if a.b.q.room - n < 25 then 376 else 136) n := by
  have p0 : s.pc = a.b.entry + 124 := h.pc
  let u1 := inst124 s
  have r0 := at_inst124 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+124,4,[]⟩] s u1 at r0
  have p1 : u1.pc = a.b.entry + 128 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst128 u1
  have r1 := at_inst128 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+128,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry + 132 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  have r2 := at_inst132 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+132,4,[]⟩] u2 (inst132 u2) at r2
  have path : Path engine os.profile a.b (roomResetLog a.b) s (inst132 u2) :=
    r0.append (r1.append (r2))
  have branch : ConditionHolds .CC u2.pstate = decide (a.b.q.room - n < 25) := by
    change ConditionHolds .CC (AddWithCarry64 (reg s 22 - reg s 21) (~~~(25#64)) true).2 = _
    rw [unsignedBelow,h.limit,h.cursor,roomNat fit]; rfl
  rw [inst132,branch] at path
  by_cases chosen : a.b.q.room - n < 25
  · have target : u2.pc+244 = a.b.entry+376 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_pos chosen,chosen,if_true,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u2.pc+4 = a.b.entry+136 := by rw [p2,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩⟩

def flagStopLog (b : Buffers) : List Event :=
  [⟨b.entry+376,4,[(.read,b.stream+48,8)]⟩,
   ⟨b.entry+380,4,[]⟩,
   ⟨b.entry+384,4,[]⟩]

theorem flagStopScope (e : Loaded l a) : Scoped os.profile a.b (flagStopLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 376)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+48,8)) (show reads os.profile a.b (a.b.stream+48) 8 from .inl g.flagRange.1))) ?_
  refine Scoped.cons (g.observed (d := 380)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 384)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem flagStop (e : Loaded l a) (h : Active a s 376 n) {flags : Address}
    (data : guardWord a.b s = flags) :
    ∃ t, Path engine os.profile a.b (flagStopLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if flags &&& 1024 = 0 then 592 else 388) n := by
  have p0 : s.pc = a.b.entry + 376 := h.pc
  have value : s.mem.read64 (reg s 20+48) = flags := by
    rw [h.stream]; exact data
  let u1 := inst376 s
  have r0 := at_inst376 (s := s) e h.frame h.live p0
    (h.frame.read e _ _ (by rw [h.stream];exact .inl e.geometry.flagRange.1))
  change Path engine os.profile a.b [⟨a.b.entry+376,4,[(.read,reg s 20+48,8)]⟩] s u1 at r0
  rw [h.stream] at r0
  have p1 : u1.pc = a.b.entry + 380 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst380 u1
  have r1 := at_inst380 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+380,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry + 384 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  have r2 := at_inst384 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+384,4,[]⟩] u2 (inst384 u2) at r2
  have path : Path engine os.profile a.b (flagStopLog a.b) s (inst384 u2) :=
    r0.append (r1.append (r2))
  have branch : ConditionHolds .EQ u2.pstate = decide (flags &&& 1024 = 0) := by
    change (((s.mem.read64 (reg s 20+48) &&& 1024) == 0)) = _
    rw [value]
    apply Bool.eq_iff_iff.mpr
    simp
  rw [inst384,branch] at path
  by_cases chosen : flags &&& 1024 = 0
  · have target : u2.pc+208 = a.b.entry+592 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_pos chosen,chosen,if_true,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u2.pc+4 = a.b.entry+388 := by rw [p2,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩⟩

def roomStopLog (b : Buffers) : List Event :=
  [⟨b.entry+388,4,[]⟩,
   ⟨b.entry+392,4,[]⟩,
   ⟨b.entry+396,4,[]⟩]

theorem roomStopScope (e : Loaded l a) : Scoped os.profile a.b (roomStopLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 388)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 392)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 396)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem roomStop (e : Loaded l a) (h : Active a s 388 n) (fit : n ≤ a.b.q.room) :
    ∃ t, Path engine os.profile a.b (roomStopLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if a.b.q.room - n < 17 then 592 else 400) n := by
  have p0 : s.pc = a.b.entry + 388 := h.pc
  let u1 := inst388 s
  have r0 := at_inst388 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+388,4,[]⟩] s u1 at r0
  have p1 : u1.pc = a.b.entry + 392 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst392 u1
  have r1 := at_inst392 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+392,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry + 396 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  have r2 := at_inst396 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+396,4,[]⟩] u2 (inst396 u2) at r2
  have path : Path engine os.profile a.b (roomStopLog a.b) s (inst396 u2) :=
    r0.append (r1.append (r2))
  have branch : ConditionHolds .CC u2.pstate = decide (a.b.q.room - n < 17) := by
    change ConditionHolds .CC (AddWithCarry64 (reg s 22 - reg s 21) (~~~(17#64)) true).2 = _
    rw [unsignedBelow,h.limit,h.cursor,roomNat fit]; rfl
  rw [inst396,branch] at path
  by_cases chosen : a.b.q.room - n < 17
  · have target : u2.pc+196 = a.b.entry+592 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_pos chosen,chosen,if_true,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u2.pc+4 = a.b.entry+400 := by rw [p2,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩⟩

def flagCreditLog (b : Buffers) : List Event :=
  [⟨b.entry+592,4,[(.read,b.stream+48,8)]⟩,
   ⟨b.entry+596,4,[]⟩,
   ⟨b.entry+600,4,[]⟩]

theorem flagCreditScope (e : Loaded l a) : Scoped os.profile a.b (flagCreditLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 592)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+48,8)) (show reads os.profile a.b (a.b.stream+48) 8 from .inl g.flagRange.1))) ?_
  refine Scoped.cons (g.observed (d := 596)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 600)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem flagCredit (e : Loaded l a) (h : Active a s 592 n) {flags : Address}
    (data : guardWord a.b s = flags) :
    ∃ t, Path engine os.profile a.b (flagCreditLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if flags &&& 4096 = 0 then 816 else 604) n ∧ reg t 9 = flags := by
  have p0 : s.pc = a.b.entry + 592 := h.pc
  have value : s.mem.read64 (reg s 20+48) = flags := by
    rw [h.stream]; exact data
  let u1 := inst592 s
  have r0 := at_inst592 (s := s) e h.frame h.live p0
    (h.frame.read e _ _ (by rw [h.stream];exact .inl e.geometry.flagRange.1))
  change Path engine os.profile a.b [⟨a.b.entry+592,4,[(.read,reg s 20+48,8)]⟩] s u1 at r0
  rw [h.stream] at r0
  have p1 : u1.pc = a.b.entry + 596 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst596 u1
  have r1 := at_inst596 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+596,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry + 600 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  have r2 := at_inst600 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+600,4,[]⟩] u2 (inst600 u2) at r2
  have path : Path engine os.profile a.b (flagCreditLog a.b) s (inst600 u2) :=
    r0.append (r1.append (r2))
  have branch : ConditionHolds .EQ u2.pstate = decide (flags &&& 4096 = 0) := by
    change (((s.mem.read64 (reg s 20+48) &&& 4096) == 0)) = _
    rw [value]
    apply Bool.eq_iff_iff.mpr
    simp
  rw [inst600,branch] at path
  by_cases chosen : flags &&& 4096 = 0
  · have target : u2.pc+216 = a.b.entry+816 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_pos chosen,chosen,if_true,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,value⟩
  · have target : u2.pc+4 = a.b.entry+604 := by rw [p2,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,value⟩

def rxCreditLog (b : Buffers) : List Event :=
  [⟨b.entry+604,4,[]⟩,
   ⟨b.entry+608,4,[]⟩]

theorem rxCreditScope (e : Loaded l a) : Scoped os.profile a.b (rxCreditLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 604)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 608)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem rxCredit (e : Loaded l a) (h : Active a s 604 n) {flags : Address}
    (data : reg s 9 = flags) :
    ∃ t, Path engine os.profile a.b (rxCreditLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if flags &&& 256 ≠ 0 then 804 else 612) n := by
  have p0 : s.pc = a.b.entry + 604 := h.pc
  let u1 := inst604 s
  have r0 := at_inst604 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+604,4,[]⟩] s u1 at r0
  have p1 : u1.pc = a.b.entry + 608 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  have r1 := at_inst608 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+608,4,[]⟩] u1 (inst608 u1) at r1
  have path : Path engine os.profile a.b (rxCreditLog a.b) s (inst608 u1) :=
    r0.append (r1)
  have branch : ConditionHolds .NE u1.pstate = decide (flags &&& 256 ≠ 0) := by
    change (!((reg s 9 &&& 256) == 0)) = _
    rw [data]
    apply Bool.eq_iff_iff.mpr
    simp
  rw [inst608,branch] at path
  by_cases chosen : flags &&& 256 ≠ 0
  · have target : u1.pc+196 = a.b.entry+804 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_pos chosen,chosen,if_true,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u1.pc+4 = a.b.entry+612 := by rw [p1,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩⟩

def roomCreditLog (b : Buffers) : List Event :=
  [⟨b.entry+612,4,[]⟩,
   ⟨b.entry+616,4,[]⟩,
   ⟨b.entry+620,4,[]⟩]

theorem roomCreditScope (e : Loaded l a) : Scoped os.profile a.b (roomCreditLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 612)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 616)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 620)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem roomCredit (e : Loaded l a) (h : Active a s 612 n) (fit : n ≤ a.b.q.room) :
    ∃ t, Path engine os.profile a.b (roomCreditLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if a.b.q.room - n < 17 then 816 else 624) n := by
  have p0 : s.pc = a.b.entry + 612 := h.pc
  let u1 := inst612 s
  have r0 := at_inst612 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+612,4,[]⟩] s u1 at r0
  have p1 : u1.pc = a.b.entry + 616 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst616 u1
  have r1 := at_inst616 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+616,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry + 620 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  have r2 := at_inst620 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+620,4,[]⟩] u2 (inst620 u2) at r2
  have path : Path engine os.profile a.b (roomCreditLog a.b) s (inst620 u2) :=
    r0.append (r1.append (r2))
  have branch : ConditionHolds .CC u2.pstate = decide (a.b.q.room - n < 17) := by
    change ConditionHolds .CC (AddWithCarry64 (reg s 22 - reg s 21) (~~~(17#64)) true).2 = _
    rw [unsignedBelow,h.limit,h.cursor,roomNat fit]; rfl
  rw [inst620,branch] at path
  by_cases chosen : a.b.q.room - n < 17
  · have target : u2.pc+196 = a.b.entry+816 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_pos chosen,chosen,if_true,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u2.pc+4 = a.b.entry+624 := by rw [p2,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩⟩

end Quic.StreamOut.ARM64
