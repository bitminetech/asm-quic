import Proofs.QuicOnAckX86TimerSites
import Proofs.QuicOnAckX86Sweep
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

variable {u : Bytes} {z : Evidence}

def resetRoleLog (b : Buffers) : List Event :=
  [⟨b.entry+843,5,[(.read,b.connection+16,8)]⟩,
   ⟨b.entry+848,2,[]⟩]

theorem resetRoleScope (e : Loaded l a) : Scoped os.profile a.b (resetRoleLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 843)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+16,8)) (.inl (g.connHit (d := 16) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 848)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem resetRole (e : Loaded l a) (h : Sweep a q k m u z s 843) :
    ∃ t, Path engine os.profile a.b (resetRoleLog a.b) s t ∧
      Sweep a q k m u z t (if wordAt u (a.b.connection+16) ≠ 0 then 901 else 850) := by
  have g := e.geometry
  have act := h.active
  let u0 := s
  have p0 : u0.rip = a.b.entry+843 := act.pc
  have hit := g.connHit (d := 16) (n := 8) (by decide) (by decide)
  have val : s.mem.readSize .q (s.regs.rbx+16) = wordAt u (a.b.connection+16) := by
    erw [act.connection,read_word _ _ (subvalid g.state hit)]
    exact h.bank.field g (d := 16) (by decide)
  have r0 := at_inst843 (s := u0) e act.frame act.live p0
  let u1 := inst843 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,5,[(.read,u0.regs.rbx+16,8)]⟩] u0 u1 at r0
  rw [p0,act.connection] at r0
  have p1 : u1.rip = a.b.entry+848 := by
    change u0.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have check : Cc.ne.eval u1.flags = decide (wordAt u (a.b.connection+16) ≠ 0) := by
    change Cc.ne.eval (Flags.sub .q (s.mem.readSize .q (s.regs.rbx+16)) 0 s.flags) = _
    rw [cmpNE,val]
  have r1 := at_inst848 (s := u1) e act.frame act.live p1
  simp only [inst848,check,decide_eq_true_eq] at r1
  by_cases take : wordAt u (a.b.connection+16) ≠ 0
  · rw [if_pos take] at r1 ⊢
    have canon : canonical (a.b.entry+901) = true :=
      (e.executable _ (g.site (d := 901) (by rw [size os];decide))).2
    have tgt : u1.rip+2+51 = a.b.entry+901 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r1
    let t := {u1 with rip := a.b.entry+901}
    change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append r1,⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.bank⟩
  · rw [if_neg take] at r1 ⊢
    have tgt : u1.rip+2 = a.b.entry+850 := by
      rw [p1,BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with rip := a.b.entry+850}
    change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append r1,⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.bank⟩

def resetConfirmedLog (b : Buffers) : List Event :=
  [⟨b.entry+850,8,[(.read,b.connection+72,8)]⟩,
   ⟨b.entry+858,2,[]⟩]

theorem resetConfirmedScope (e : Loaded l a) : Scoped os.profile a.b (resetConfirmedLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 850)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+72,8)) (.inl (g.connHit (d := 72) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 858)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem resetConfirmed (e : Loaded l a) (h : Sweep a q k m u z s 850) :
    ∃ t, Path engine os.profile a.b (resetConfirmedLog a.b) s t ∧
      Sweep a q k m u z t (if wordAt u (a.b.connection+72) &&& 8 ≠ 0 then 901 else 860) := by
  have g := e.geometry
  have act := h.active
  let u0 := s
  have p0 : u0.rip = a.b.entry+850 := act.pc
  have hit := g.connHit (d := 72) (n := 8) (by decide) (by decide)
  have val : s.mem.readSize .q (s.regs.rbx+72) = wordAt u (a.b.connection+72) := by
    erw [act.connection,read_word _ _ (subvalid g.state hit)]
    exact h.bank.field g (d := 72) (by decide)
  have r0 := at_inst850 (s := u0) e act.frame act.live p0
  let u1 := inst850 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,8,[(.read,u0.regs.rbx+72,8)]⟩] u0 u1 at r0
  rw [p0,act.connection] at r0
  have p1 : u1.rip = a.b.entry+858 := by
    change u0.rip+8 = _
    rw [p0,BitVec.add_assoc];rfl
  have check : Cc.ne.eval u1.flags = decide (wordAt u (a.b.connection+72) &&& 8 ≠ 0) := by
    change (!Cc.e.eval (Flags.logic .q ((s.mem.readSize .q (s.regs.rbx+72)) &&& 8) s.undefBit.1 s.flags)) = _
    rw [testBit,val];simp
  have r1 := at_inst858 (s := u1) e act.frame act.live p1
  simp only [inst858,check,decide_eq_true_eq] at r1
  by_cases take : wordAt u (a.b.connection+72) &&& 8 ≠ 0
  · rw [if_pos take] at r1 ⊢
    have canon : canonical (a.b.entry+901) = true :=
      (e.executable _ (g.site (d := 901) (by rw [size os];decide))).2
    have tgt : u1.rip+2+41 = a.b.entry+901 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r1
    let t := {u1 with rip := a.b.entry+901}
    change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append r1,⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.bank⟩
  · rw [if_neg take] at r1 ⊢
    have tgt : u1.rip+2 = a.b.entry+860 := by
      rw [p1,BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with rip := a.b.entry+860}
    change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append r1,⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.bank⟩

end Quic.OnAck.X86_64
