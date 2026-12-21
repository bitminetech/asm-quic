import Proofs.QuicOnAckX86GetSlot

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

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

def retireFlagLog (b : Buffers) (v : Address) : List Event :=
  [⟨b.entry+377,4,[(.read,v+16,8)]⟩,
   ⟨b.entry+381,7,[]⟩,
   ⟨b.entry+388,2,[]⟩]

theorem retireFlagScope (e : Loaded l a) (data : RowData a.b u v row) : Scoped os.profile a.b (retireFlagLog a.b v) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 377)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,v+16,8)) (.inl (data.hit g (d := 16) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 381)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 388)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem retireFlag (e : Loaded l a) (h : Indexed a q k m u z n s 377)
    (ptr : s.regs.rax = v) (data : RowData a.b u v row) :
    ∃ t, Path engine os.profile a.b (retireFlagLog a.b v) s t ∧
      Indexed a q k m u z n t (if row.info &&& 16777216 = 0 then 323 else 390) ∧
      t.regs.rax = v ∧ t.regs.rcx = row.info := by
  have g := e.geometry
  have act := h.sweep.active
  have hit := data.hit g (d := 16) (by decide)
  have fit := subvalid g.state hit
  let u0 := s
  have p0 : u0.rip = a.b.entry+377 := act.pc
  have val : s.mem.readSize .q (s.regs.rax+16) = row.info := by
    erw [ptr,read_word _ _ fit]
    exact (h.sweep.bank.stateWord g hit).trans data.info
  have r0 := at_inst377 (s := u0) e act.frame act.live p0
  let u1 := inst377 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,4,[(.read,u0.regs.rax+16,8)]⟩] u0 u1 at r0
  rw [p0,ptr] at r0
  have p1 : u1.rip = a.b.entry+381 := by
    change u0.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst381 (s := u1) e act.frame act.live p1
  let u2 := inst381 u1
  change Path engine os.profile a.b [⟨u1.rip,7,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+388 := by
    change u1.rip+7 = _
    rw [p1,BitVec.add_assoc];rfl
  have check : Cc.e.eval u2.flags = decide (row.info &&& 16777216 = 0) := by
    change Cc.e.eval (Flags.logic .q ((s.mem.readSize .q (s.regs.rax+16)) &&& 16777216) u1.undefBit.1 u1.flags) = _
    rw [testBit,val]
  have r2 := at_inst388 (s := u2) e act.frame act.live p2
  simp only [inst388,check,decide_eq_true_eq] at r2
  by_cases take : row.info &&& 16777216 = 0
  · rw [if_pos take] at r2 ⊢
    have canon : canonical (a.b.entry+323) = true :=
      (e.executable _ (e.geometry.site (d := 323) (by rw [size os];decide))).2
    have tgt : u2.rip+2+(-67) = a.b.entry+323 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r2
    let t := {u2 with rip := a.b.entry+323}
    change Path engine os.profile a.b [⟨u2.rip,2,[]⟩] u2 t at r2
    rw [p2] at r2
    exact ⟨t,r0.append (r1.append r2),⟨⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.sweep.bank⟩,h.index⟩,ptr,val⟩
  · rw [if_neg take] at r2 ⊢
    have tgt : u2.rip+2 = a.b.entry+390 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r2
    let t := {u2 with rip := a.b.entry+390}
    change Path engine os.profile a.b [⟨u2.rip,2,[]⟩] u2 t at r2
    rw [p2] at r2
    exact ⟨t,r0.append (r1.append r2),⟨⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.sweep.bank⟩,h.index⟩,ptr,val⟩

def growthFlagLog (b : Buffers) (v : Address) : List Event :=
  [⟨b.entry+754,4,[(.read,v+16,8)]⟩,
   ⟨b.entry+758,7,[]⟩,
   ⟨b.entry+765,2,[]⟩]

theorem growthFlagScope (e : Loaded l a) (data : RowData a.b u v row) : Scoped os.profile a.b (growthFlagLog a.b v) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 754)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,v+16,8)) (.inl (data.hit g (d := 16) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 758)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 765)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem growthFlag (e : Loaded l a) (h : Indexed a q k m u z n s 754)
    (ptr : s.regs.rax = v) (data : RowData a.b u v row) :
    ∃ t, Path engine os.profile a.b (growthFlagLog a.b v) s t ∧
      Indexed a q k m u z n t (if row.info &&& 134217728 = 0 then 704 else 767) ∧
      t.regs.rax = v ∧ t.regs.rcx = row.info := by
  have g := e.geometry
  have act := h.sweep.active
  have hit := data.hit g (d := 16) (by decide)
  have fit := subvalid g.state hit
  let u0 := s
  have p0 : u0.rip = a.b.entry+754 := act.pc
  have val : s.mem.readSize .q (s.regs.rax+16) = row.info := by
    erw [ptr,read_word _ _ fit]
    exact (h.sweep.bank.stateWord g hit).trans data.info
  have r0 := at_inst754 (s := u0) e act.frame act.live p0
  let u1 := inst754 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,4,[(.read,u0.regs.rax+16,8)]⟩] u0 u1 at r0
  rw [p0,ptr] at r0
  have p1 : u1.rip = a.b.entry+758 := by
    change u0.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst758 (s := u1) e act.frame act.live p1
  let u2 := inst758 u1
  change Path engine os.profile a.b [⟨u1.rip,7,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+765 := by
    change u1.rip+7 = _
    rw [p1,BitVec.add_assoc];rfl
  have check : Cc.e.eval u2.flags = decide (row.info &&& 134217728 = 0) := by
    change Cc.e.eval (Flags.logic .q ((s.mem.readSize .q (s.regs.rax+16)) &&& 134217728) u1.undefBit.1 u1.flags) = _
    rw [testBit,val]
  have r2 := at_inst765 (s := u2) e act.frame act.live p2
  simp only [inst765,check,decide_eq_true_eq] at r2
  by_cases take : row.info &&& 134217728 = 0
  · rw [if_pos take] at r2 ⊢
    have canon : canonical (a.b.entry+704) = true :=
      (e.executable _ (e.geometry.site (d := 704) (by rw [size os];decide))).2
    have tgt : u2.rip+2+(-63) = a.b.entry+704 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r2
    let t := {u2 with rip := a.b.entry+704}
    change Path engine os.profile a.b [⟨u2.rip,2,[]⟩] u2 t at r2
    rw [p2] at r2
    exact ⟨t,r0.append (r1.append r2),⟨⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.sweep.bank⟩,h.index⟩,ptr,val⟩
  · rw [if_neg take] at r2 ⊢
    have tgt : u2.rip+2 = a.b.entry+767 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r2
    let t := {u2 with rip := a.b.entry+767}
    change Path engine os.profile a.b [⟨u2.rip,2,[]⟩] u2 t at r2
    rw [p2] at r2
    exact ⟨t,r0.append (r1.append r2),⟨⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.sweep.bank⟩,h.index⟩,ptr,val⟩

end Quic.OnAck.X86_64
