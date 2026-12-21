import Proofs.QuicOnAckX86Tests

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

def sentinelLog (b : Buffers) : List Event :=
  [⟨b.entry+120,4,[]⟩,
   ⟨b.entry+124,2,[]⟩]

theorem sentinelScope (e : Loaded l a) : Scoped os.profile a.b (sentinelLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 120)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 124)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem sentinel (e : Loaded l a) (h : Comparing a q k m s 120) :
    ∃ t, Path engine os.profile a.b (sentinelLog a.b) s t ∧
      Comparing a q k m t (if (prior a.b m k) ≠ -1 then 157 else 126) := by
  have g := e.geometry
  have act := h.active
  let u0 := s
  have p0 : u0.rip = a.b.entry+120 := act.pc
  have r0 := at_inst120 (s := u0) e act.frame act.live p0
  let u1 := inst120 u0
  change Path engine os.profile a.b [⟨u0.rip,4,[]⟩] u0 u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+124 := by
    change u0.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have check : Cc.ne.eval u1.flags = decide ((prior a.b m k) ≠ -1) := by
    change Cc.ne.eval (Flags.sub .q s.regs.rdx (-1) s.flags) = _
    rw [cmpNE,h.old]
  have r1 := at_inst124 (s := u1) e act.frame act.live p1
  simp only [inst124,check,decide_eq_true_eq] at r1
  by_cases take : (prior a.b m k) ≠ -1
  · rw [if_pos take] at r1 ⊢
    have canon : canonical (a.b.entry+157) = true :=
      (e.executable _ (g.site (d := 157) (by rw [size os];decide))).2
    have tgt : u1.rip+2+31 = a.b.entry+157 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r1
    let t := {u1 with rip := a.b.entry+157}
    change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append r1,⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.bank,h.ptr,h.high,h.old⟩
  · rw [if_neg take] at r1 ⊢
    have tgt : u1.rip+2 = a.b.entry+126 := by
      rw [p1,BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with rip := a.b.entry+126}
    change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append r1,⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.bank,h.ptr,h.high,h.old⟩

def peerSpaceLog (b : Buffers) : List Event :=
  [⟨b.entry+126,4,[]⟩,
   ⟨b.entry+130,2,[]⟩]

theorem peerSpaceScope (e : Loaded l a) : Scoped os.profile a.b (peerSpaceLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 126)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 130)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem peerSpace (e : Loaded l a) (h : Comparing a q k m s 126) :
    ∃ t, Path engine os.profile a.b (peerSpaceLog a.b) s t ∧
      Comparing a q k m t (if q.space ≠ 1 then 162 else 132) := by
  have g := e.geometry
  have act := h.active
  let u0 := s
  have p0 : u0.rip = a.b.entry+126 := act.pc
  have r0 := at_inst126 (s := u0) e act.frame act.live p0
  let u1 := inst126 u0
  change Path engine os.profile a.b [⟨u0.rip,4,[]⟩] u0 u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+130 := by
    change u0.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have check : Cc.ne.eval u1.flags = decide (q.space ≠ 1) := by
    change Cc.ne.eval (Flags.sub .q s.regs.rbp 1 s.flags) = _
    rw [cmpNE,act.space]
  have r1 := at_inst130 (s := u1) e act.frame act.live p1
  simp only [inst130,check,decide_eq_true_eq] at r1
  by_cases take : q.space ≠ 1
  · rw [if_pos take] at r1 ⊢
    have canon : canonical (a.b.entry+162) = true :=
      (e.executable _ (g.site (d := 162) (by rw [size os];decide))).2
    have tgt : u1.rip+2+30 = a.b.entry+162 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r1
    let t := {u1 with rip := a.b.entry+162}
    change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append r1,⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.bank,h.ptr,h.high,h.old⟩
  · rw [if_neg take] at r1 ⊢
    have tgt : u1.rip+2 = a.b.entry+132 := by
      rw [p1,BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with rip := a.b.entry+132}
    change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append r1,⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.bank,h.ptr,h.high,h.old⟩

def peerRoleLog (b : Buffers) : List Event :=
  [⟨b.entry+132,5,[(.read,b.connection+16,8)]⟩,
   ⟨b.entry+137,2,[]⟩]

theorem peerRoleScope (e : Loaded l a) : Scoped os.profile a.b (peerRoleLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 132)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+16,8)) (.inl (g.connHit (d := 16) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 137)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem peerRole (e : Loaded l a) (h : Comparing a q k m s 132) :
    ∃ t, Path engine os.profile a.b (peerRoleLog a.b) s t ∧
      Comparing a q k m t (if wordAt m (a.b.connection+16) ≠ 0 then 162 else 139) := by
  have g := e.geometry
  have act := h.active
  let u0 := s
  have p0 : u0.rip = a.b.entry+132 := act.pc
  have hit := g.connHit (d := 16) (n := 8) (by decide) (by decide)
  have val : s.mem.readSize .q (s.regs.rbx+16) = wordAt m (a.b.connection+16) := by
    erw [act.connection,read_word _ _ (subvalid g.state hit)]
    exact h.bank.field g (d := 16) (by decide)
  have r0 := at_inst132 (s := u0) e act.frame act.live p0
  let u1 := inst132 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,5,[(.read,u0.regs.rbx+16,8)]⟩] u0 u1 at r0
  rw [p0,act.connection] at r0
  have p1 : u1.rip = a.b.entry+137 := by
    change u0.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have check : Cc.ne.eval u1.flags = decide (wordAt m (a.b.connection+16) ≠ 0) := by
    change Cc.ne.eval (Flags.sub .q (s.mem.readSize .q (s.regs.rbx+16)) 0 s.flags) = _
    rw [cmpNE,val]
  have r1 := at_inst137 (s := u1) e act.frame act.live p1
  simp only [inst137,check,decide_eq_true_eq] at r1
  by_cases take : wordAt m (a.b.connection+16) ≠ 0
  · rw [if_pos take] at r1 ⊢
    have canon : canonical (a.b.entry+162) = true :=
      (e.executable _ (g.site (d := 162) (by rw [size os];decide))).2
    have tgt : u1.rip+2+23 = a.b.entry+162 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r1
    let t := {u1 with rip := a.b.entry+162}
    change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append r1,⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.bank,h.ptr,h.high,h.old⟩
  · rw [if_neg take] at r1 ⊢
    have tgt : u1.rip+2 = a.b.entry+139 := by
      rw [p1,BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with rip := a.b.entry+139}
    change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append r1,⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.bank,h.ptr,h.high,h.old⟩

def confirmedLog (b : Buffers) : List Event :=
  [⟨b.entry+139,8,[(.read,b.connection+72,8)]⟩,
   ⟨b.entry+147,2,[]⟩]

theorem confirmedScope (e : Loaded l a) : Scoped os.profile a.b (confirmedLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 139)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+72,8)) (.inl (g.connHit (d := 72) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 147)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem confirmed (e : Loaded l a) (h : Comparing a q k m s 139) :
    ∃ t, Path engine os.profile a.b (confirmedLog a.b) s t ∧
      Comparing a q k m t (if wordAt m (a.b.connection+72) &&& 8 ≠ 0 then 162 else 149) := by
  have g := e.geometry
  have act := h.active
  let u0 := s
  have p0 : u0.rip = a.b.entry+139 := act.pc
  have hit := g.connHit (d := 72) (n := 8) (by decide) (by decide)
  have val : s.mem.readSize .q (s.regs.rbx+72) = wordAt m (a.b.connection+72) := by
    erw [act.connection,read_word _ _ (subvalid g.state hit)]
    exact h.bank.field g (d := 72) (by decide)
  have r0 := at_inst139 (s := u0) e act.frame act.live p0
  let u1 := inst139 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,8,[(.read,u0.regs.rbx+72,8)]⟩] u0 u1 at r0
  rw [p0,act.connection] at r0
  have p1 : u1.rip = a.b.entry+147 := by
    change u0.rip+8 = _
    rw [p0,BitVec.add_assoc];rfl
  have check : Cc.ne.eval u1.flags = decide (wordAt m (a.b.connection+72) &&& 8 ≠ 0) := by
    change (!Cc.e.eval (Flags.logic .q ((s.mem.readSize .q (s.regs.rbx+72)) &&& 8) s.undefBit.1 s.flags)) = _
    rw [testBit,val];simp
  have r1 := at_inst147 (s := u1) e act.frame act.live p1
  simp only [inst147,check,decide_eq_true_eq] at r1
  by_cases take : wordAt m (a.b.connection+72) &&& 8 ≠ 0
  · rw [if_pos take] at r1 ⊢
    have canon : canonical (a.b.entry+162) = true :=
      (e.executable _ (g.site (d := 162) (by rw [size os];decide))).2
    have tgt : u1.rip+2+13 = a.b.entry+162 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r1
    let t := {u1 with rip := a.b.entry+162}
    change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append r1,⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.bank,h.ptr,h.high,h.old⟩
  · rw [if_neg take] at r1 ⊢
    have tgt : u1.rip+2 = a.b.entry+149 := by
      rw [p1,BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with rip := a.b.entry+149}
    change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append r1,⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.bank,h.ptr,h.high,h.old⟩

def olderLog (b : Buffers) : List Event :=
  [⟨b.entry+157,3,[]⟩,
   ⟨b.entry+160,2,[]⟩]

theorem olderScope (e : Loaded l a) : Scoped os.profile a.b (olderLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 157)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 160)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem older (e : Loaded l a) (h : Comparing a q k m s 157) :
    ∃ t, Path engine os.profile a.b (olderLog a.b) s t ∧
      Comparing a q k m t (if (largest a.b m).toNat ≤ (prior a.b m k).toNat then 166 else 162) := by
  have g := e.geometry
  have act := h.active
  let u0 := s
  have p0 : u0.rip = a.b.entry+157 := act.pc
  have r0 := at_inst157 (s := u0) e act.frame act.live p0
  let u1 := inst157 u0
  change Path engine os.profile a.b [⟨u0.rip,3,[]⟩] u0 u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+160 := by
    change u0.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have check : Cc.be.eval u1.flags = decide ((largest a.b m).toNat ≤ (prior a.b m k).toNat) := by
    change Cc.be.eval (Flags.sub .q s.regs.rcx s.regs.rdx s.flags) = _
    rw [cmpLE,h.high,h.old]
  have r1 := at_inst160 (s := u1) e act.frame act.live p1
  simp only [inst160,check,decide_eq_true_eq] at r1
  by_cases take : (largest a.b m).toNat ≤ (prior a.b m k).toNat
  · rw [if_pos take] at r1 ⊢
    have canon : canonical (a.b.entry+166) = true :=
      (e.executable _ (g.site (d := 166) (by rw [size os];decide))).2
    have tgt : u1.rip+2+4 = a.b.entry+166 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r1
    let t := {u1 with rip := a.b.entry+166}
    change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append r1,⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.bank,h.ptr,h.high,h.old⟩
  · rw [if_neg take] at r1 ⊢
    have tgt : u1.rip+2 = a.b.entry+162 := by
      rw [p1,BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with rip := a.b.entry+162}
    change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append r1,⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.bank,h.ptr,h.high,h.old⟩

end Quic.OnAck.X86_64
