import Proofs.QuicOnAckX86Indexed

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

open Quic.StreamFree.Registered (subinside)

def retireGuardLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+323,5,[(.read,cell p b 8,8)]⟩,
   ⟨b.entry+328,7,[(.read,b.connection+2216,8)]⟩,
   ⟨b.entry+335,6,[]⟩]

theorem retireGuardScope (e : Loaded l a) : Scoped os.profile a.b (retireGuardLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 323)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 8,8)) (.inr (.inr (.inr (subinside (Geometry.scratchStack os.profile a.b) (g.frameWord (off := 8) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 328)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+2216,8)) (.inl (g.connHit (d := 2216) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 335)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem retireGuard (e : Loaded l a) (h : Indexed a q k m u z n s 323)
    (count : wordAt u (a.b.connection+2216) = v) :
    ∃ t, Path engine os.profile a.b (retireGuardLog os.profile a.b) s t ∧
      if v.toNat ≤ n.toNat then Sweep a q k m u z t 559
      else Indexed a q k m u z n t 341 ∧ t.regs.rdi = n := by
  have g := e.geometry
  have hit := g.connHit (d := 2216) (n := 8) (by decide) (by decide)
  have val := (h.sweep.bank.field g (d := 2216) (by decide)).trans count
  have act := h.sweep.active
  let u0 := s
  have p0 : u0.rip = a.b.entry+323 := act.pc
  have r0 := at_inst323 (s := u0) e act.frame act.live p0
  let u1 := inst323 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,5,[(.read,u0.regs.rsp+8,8)]⟩] u0 u1 at r0
  rw [p0,act.sp] at r0
  have p1 : u1.rip = a.b.entry+328 := by
    change u0.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst328 (s := u1) e act.frame act.live p1
  let u2 := inst328 u1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,7,[(.read,u1.regs.rbx+2216,8)]⟩] u1 u2 at r1
  rw [p1,show u1.regs.rbx = a.b.connection from act.connection] at r1
  have p2 : u2.rip = a.b.entry+335 := by
    change u1.rip+7 = _
    rw [p1,BitVec.add_assoc];rfl
  have ix : u1.regs.rdi = n := by
    change u0.mem.readSize .q (u0.regs.rsp+8) = _
    rw [act.sp]
    exact (read_word _ _ (subvalid g.scratch
      (g.frameWord (off := 8) (w := 8) (by cases os <;> decide) (by decide)))).trans h.index
  have len : u1.mem.readSize .q (u1.regs.rbx+2216) = v := by
    rw [show u1.regs.rbx = a.b.connection from act.connection]
    exact (read_word _ _ (subvalid g.state hit)).trans val
  have test : Cc.ae.eval u2.flags = decide (v.toNat ≤ n.toNat) := by
    change (!Cc.b.eval (Flags.sub .q u1.regs.rdi (u1.mem.readSize .q (u1.regs.rbx+2216)) u1.flags)) = _
    rw [unsignedBelow,ix,len]
    by_cases c : v.toNat ≤ n.toNat
    · rw [decide_eq_true c,decide_eq_false (Nat.not_lt.mpr c)];rfl
    rw [decide_eq_false c,decide_eq_true (Nat.lt_of_not_ge c)];rfl
  have r2 := at_inst335 (s := u2) e act.frame act.live p2
  simp only [inst335,test,decide_eq_true_eq] at r2
  by_cases take : v.toNat ≤ n.toNat
  · rw [if_pos take] at r2
    have canon : canonical (a.b.entry+559) = true :=
      (e.executable _ (e.geometry.site (d := 559) (by rw [size os];decide))).2
    have tgt : u2.rip+6+(218) = a.b.entry+559 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r2
    let t := {u2 with rip := a.b.entry+559}
    change Path engine os.profile a.b [⟨u2.rip,6,[]⟩] u2 t at r2
    rw [p2] at r2
    refine ⟨t,r0.append (r1.append r2),?_⟩
    rw [if_pos take]
    exact ⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.sweep.bank⟩
  · rw [if_neg take] at r2
    have tgt : u2.rip+6 = a.b.entry+341 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r2
    let t := {u2 with rip := a.b.entry+341}
    change Path engine os.profile a.b [⟨u2.rip,6,[]⟩] u2 t at r2
    rw [p2] at r2
    refine ⟨t,r0.append (r1.append r2),?_⟩
    rw [if_neg take]
    exact ⟨⟨⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.sweep.bank⟩,h.index⟩,ix⟩

def growthGuardLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+704,5,[(.read,cell p b 8,8)]⟩,
   ⟨b.entry+709,7,[(.read,b.connection+2216,8)]⟩,
   ⟨b.entry+716,2,[]⟩]

theorem growthGuardScope (e : Loaded l a) : Scoped os.profile a.b (growthGuardLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 704)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 8,8)) (.inr (.inr (.inr (subinside (Geometry.scratchStack os.profile a.b) (g.frameWord (off := 8) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 709)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+2216,8)) (.inl (g.connHit (d := 2216) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 716)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem growthGuard (e : Loaded l a) (h : Indexed a q k m u z n s 704)
    (count : wordAt u (a.b.connection+2216) = v) :
    ∃ t, Path engine os.profile a.b (growthGuardLog os.profile a.b) s t ∧
      if v.toNat ≤ n.toNat then Sweep a q k m u z t 821
      else Indexed a q k m u z n t 718 ∧ t.regs.rdi = n := by
  have g := e.geometry
  have hit := g.connHit (d := 2216) (n := 8) (by decide) (by decide)
  have val := (h.sweep.bank.field g (d := 2216) (by decide)).trans count
  have act := h.sweep.active
  let u0 := s
  have p0 : u0.rip = a.b.entry+704 := act.pc
  have r0 := at_inst704 (s := u0) e act.frame act.live p0
  let u1 := inst704 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,5,[(.read,u0.regs.rsp+8,8)]⟩] u0 u1 at r0
  rw [p0,act.sp] at r0
  have p1 : u1.rip = a.b.entry+709 := by
    change u0.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst709 (s := u1) e act.frame act.live p1
  let u2 := inst709 u1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,7,[(.read,u1.regs.rbx+2216,8)]⟩] u1 u2 at r1
  rw [p1,show u1.regs.rbx = a.b.connection from act.connection] at r1
  have p2 : u2.rip = a.b.entry+716 := by
    change u1.rip+7 = _
    rw [p1,BitVec.add_assoc];rfl
  have ix : u1.regs.rdi = n := by
    change u0.mem.readSize .q (u0.regs.rsp+8) = _
    rw [act.sp]
    exact (read_word _ _ (subvalid g.scratch
      (g.frameWord (off := 8) (w := 8) (by cases os <;> decide) (by decide)))).trans h.index
  have len : u1.mem.readSize .q (u1.regs.rbx+2216) = v := by
    rw [show u1.regs.rbx = a.b.connection from act.connection]
    exact (read_word _ _ (subvalid g.state hit)).trans val
  have test : Cc.ae.eval u2.flags = decide (v.toNat ≤ n.toNat) := by
    change (!Cc.b.eval (Flags.sub .q u1.regs.rdi (u1.mem.readSize .q (u1.regs.rbx+2216)) u1.flags)) = _
    rw [unsignedBelow,ix,len]
    by_cases c : v.toNat ≤ n.toNat
    · rw [decide_eq_true c,decide_eq_false (Nat.not_lt.mpr c)];rfl
    rw [decide_eq_false c,decide_eq_true (Nat.lt_of_not_ge c)];rfl
  have r2 := at_inst716 (s := u2) e act.frame act.live p2
  simp only [inst716,test,decide_eq_true_eq] at r2
  by_cases take : v.toNat ≤ n.toNat
  · rw [if_pos take] at r2
    have canon : canonical (a.b.entry+821) = true :=
      (e.executable _ (e.geometry.site (d := 821) (by rw [size os];decide))).2
    have tgt : u2.rip+2+(103) = a.b.entry+821 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r2
    let t := {u2 with rip := a.b.entry+821}
    change Path engine os.profile a.b [⟨u2.rip,2,[]⟩] u2 t at r2
    rw [p2] at r2
    refine ⟨t,r0.append (r1.append r2),?_⟩
    rw [if_pos take]
    exact ⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.sweep.bank⟩
  · rw [if_neg take] at r2
    have tgt : u2.rip+2 = a.b.entry+718 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r2
    let t := {u2 with rip := a.b.entry+718}
    change Path engine os.profile a.b [⟨u2.rip,2,[]⟩] u2 t at r2
    rw [p2] at r2
    refine ⟨t,r0.append (r1.append r2),?_⟩
    rw [if_neg take]
    exact ⟨⟨⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.sweep.bank⟩,h.index⟩,ix⟩

end Quic.OnAck.X86_64
