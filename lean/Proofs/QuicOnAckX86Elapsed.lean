import Proofs.QuicOnAckX86ClockCheck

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

def orderedCheckLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+597,5,[(.read,cell p b 32,8)]⟩,
   ⟨b.entry+602,2,[]⟩]

theorem orderedCheckScope (e : Loaded l a) : Scoped os.profile a.b (orderedCheckLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 597)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 32,8)) (.inr (.inr (.inr (Quic.StreamFree.Registered.subinside (Geometry.scratchStack _ _) (g.frameWord (off := 32) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 602)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem orderedCheck (e : Loaded l a) (h : Sweep a q k m u z s 597)
    (now : s.regs.rax = receivedAt a.b u) (sent : z.stamp = some v) :
    ∃ t, Path engine os.profile a.b (orderedCheckLog os.profile a.b) s t ∧
      Sweep a q k m u z t (if (receivedAt a.b u).toNat < v.toNat then 651 else 604) ∧
      t.regs.rax = receivedAt a.b u - v := by
  have act := h.active
  let u0 := s
  have g := e.geometry
  have seen : (32,v) ∈ localSlots a q k m z := by simp [localSlots,sent]
  have slot := h.bank.aligned _ _ seen
  have fit := subvalid g.scratch slot.1
  have p0 : u0.rip = a.b.entry+597 := act.pc
  have stored : s.mem.readSize .q (s.regs.rsp+32) = v := by
    erw [act.sp,read_word _ _ fit]
    exact h.bank.value _ _ seen
  have r0 := at_inst597 (s := u0) e act.frame act.live p0
  let u1 := inst597 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,5,[(.read,u0.regs.rsp+32,8)]⟩] u0 u1 at r0
  rw [p0,act.sp] at r0
  have p1 : u1.rip = a.b.entry+602 := by
    change u0.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have check : Cc.b.eval u1.flags = decide ((receivedAt a.b u).toNat < v.toNat) := by
    change Cc.b.eval (Flags.sub .q s.regs.rax (s.mem.readSize .q (s.regs.rsp+32)) s.flags) = _
    rw [unsignedBelow,now,stored]
  have diff : u1.regs.rax = receivedAt a.b u - v :=
    by change s.regs.rax - s.mem.readSize .q (s.regs.rsp+32) = _;rw [now,stored]
  have r1 := at_inst602 (s := u1) e act.frame act.live p1
  simp only [inst602,check,decide_eq_true_eq] at r1
  by_cases take : (receivedAt a.b u).toNat < v.toNat
  · rw [if_pos take] at r1 ⊢
    have canon : canonical (a.b.entry+651) = true :=
      (e.executable _ (e.geometry.site (d := 651) (by rw [size os];decide))).2
    have tgt : u1.rip+2+47 = a.b.entry+651 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r1
    let t := {u1 with rip := a.b.entry+651}
    change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append r1,⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.bank⟩,diff⟩
  · rw [if_neg take] at r1 ⊢
    have tgt : u1.rip+2 = a.b.entry+604 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with rip := a.b.entry+604}
    change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append r1,⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.bank⟩,diff⟩

end Quic.OnAck.X86_64
