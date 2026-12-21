import Proofs.QuicOnAckX86RecordProbeRead

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid)

variable {s : Cpu}


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

namespace RecordProbe

variable {v : Held} {i : Nat} {row : Range}

def belowLog (b : Buffers) : List Event :=
  [⟨b.entry+439,3,[]⟩,
   ⟨b.entry+442,2,[]⟩]

theorem belowScope (e : Loaded l a) : Scoped os.profile a.b (belowLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 439)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 442)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem below (e : Loaded l a) (h : Cursor a q m v s 439 (i+1))
    (data : PairData a.b m i row) (lower : (s.regs.r10).toNat = row.smallest) (upper : (s.regs.r11).toNat = row.largest) :
    ∃ t, Path engine os.profile a.b (belowLog a.b) s t ∧
      Cursor a q m v t (if v.pn.toNat < row.smallest then 414 else 444) (i+1) ∧
      (t.regs.r11).toNat = row.largest := by
  have act := h.active
  let u0 := s
  have p0 : u0.rip = a.b.entry+439 := act.pc
  have r0 := at_inst439 (s := u0) e act.frame act.live p0
  let u1 := inst439 u0
  change Path engine os.profile a.b [⟨u0.rip,3,[]⟩] u0 u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+442 := by
    change u0.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have test : Cc.b.eval u1.flags = decide (v.pn.toNat < row.smallest) := by
    change Cc.b.eval (Flags.sub .q s.regs.rdx s.regs.r10 s.flags) = _
    rw [unsignedBelow,h.pn,lower]
  have r1 := at_inst442 (s := u1) e act.frame act.live p1
  simp only [inst442,test,decide_eq_true_eq] at r1
  by_cases take : v.pn.toNat < row.smallest
  · rw [if_pos take] at r1 ⊢
    have canon : canonical (a.b.entry+414) = true :=
      (e.executable _ (e.geometry.site (d := 414) (by rw [size os];decide))).2
    have tgt : u1.rip+2+(-30) = a.b.entry+414 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r1
    let t := {u1 with rip := a.b.entry+414}
    change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append r1,⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.mem,h.pn,h.ptr,h.info,h.index⟩,upper⟩
  · rw [if_neg take] at r1 ⊢
    have tgt : u1.rip+(2) = a.b.entry+444 := by
      rw [p1,BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with rip := a.b.entry+444}
    change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append r1,⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.mem,h.pn,h.ptr,h.info,h.index⟩,upper⟩

def aboveLog (b : Buffers) : List Event :=
  [⟨b.entry+444,3,[]⟩,
   ⟨b.entry+447,2,[]⟩]

theorem aboveScope (e : Loaded l a) : Scoped os.profile a.b (aboveLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 444)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 447)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem above (e : Loaded l a) (h : Cursor a q m v s 444 (i+1))
    (data : PairData a.b m i row) (upper : (s.regs.r11).toNat = row.largest) :
    ∃ t, Path engine os.profile a.b (aboveLog a.b) s t ∧
      Cursor a q m v t (if row.largest < v.pn.toNat then 414 else 449) (i+1) := by
  have act := h.active
  let u0 := s
  have p0 : u0.rip = a.b.entry+444 := act.pc
  have r0 := at_inst444 (s := u0) e act.frame act.live p0
  let u1 := inst444 u0
  change Path engine os.profile a.b [⟨u0.rip,3,[]⟩] u0 u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+447 := by
    change u0.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have test : Cc.a.eval u1.flags = decide (row.largest < v.pn.toNat) := by
    rw [show Cc.a.eval u1.flags = (!Cc.be.eval u1.flags) by simp [Cc.eval]]
    change (!Cc.be.eval (Flags.sub .q s.regs.rdx s.regs.r11 s.flags)) = _
    rw [cmpLE,h.pn,upper]
    by_cases le : v.pn.toNat ≤ row.largest
    · rw [decide_eq_true le,decide_eq_false (Nat.not_lt.mpr le)];rfl
    rw [decide_eq_false le,decide_eq_true (Nat.lt_of_not_ge le)];rfl
  have r1 := at_inst447 (s := u1) e act.frame act.live p1
  simp only [inst447,test,decide_eq_true_eq] at r1
  by_cases take : row.largest < v.pn.toNat
  · rw [if_pos take] at r1 ⊢
    have canon : canonical (a.b.entry+414) = true :=
      (e.executable _ (e.geometry.site (d := 414) (by rw [size os];decide))).2
    have tgt : u1.rip+2+(-35) = a.b.entry+414 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r1
    let t := {u1 with rip := a.b.entry+414}
    change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append r1,⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.mem,h.pn,h.ptr,h.info,h.index⟩⟩
  · rw [if_neg take] at r1 ⊢
    have tgt : u1.rip+(2) = a.b.entry+449 := by
      rw [p1,BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with rip := a.b.entry+449}
    change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append r1,⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.mem,h.pn,h.ptr,h.info,h.index⟩⟩


end RecordProbe
end Quic.OnAck.X86_64
