import Proofs.QuicOnAckX86Unwind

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

def sampleGateLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+571,5,[(.read,cell p b 16,8)]⟩,
   ⟨b.entry+576,3,[]⟩,
   ⟨b.entry+579,3,[]⟩,
   ⟨b.entry+582,2,[]⟩]

theorem sampleGateScope (e : Loaded l a) : Scoped os.profile a.b (sampleGateLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 571)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 16,8)) (.inr (.inr (.inr (Quic.StreamFree.Registered.subinside (Geometry.scratchStack _ _) (g.frameWord (off := 16) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 576)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 579)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 582)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem sampleGate (e : Loaded l a) (h : Sweep a q k m u z s 571) :
    ∃ t, Path engine os.profile a.b (sampleGateLog os.profile a.b) s t ∧
      Sweep a q k m u z t (if z.flags &&& 6 ≠ 6 then 651 else 584) := by
  have act := h.active
  let u0 := s
  have p0 : u0.rip = a.b.entry+571 := act.pc
  have r0 := at_inst571 (s := u0) e act.frame act.live p0
  let u1 := inst571 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,5,[(.read,u0.regs.rsp+16,8)]⟩] u0 u1 at r0
  rw [p0,act.sp] at r0
  have p1 : u1.rip = a.b.entry+576 := by
    change u0.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst576 (s := u1) e act.frame act.live p1
  let u2 := inst576 u1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+579 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst579 (s := u2) e act.frame act.live p2
  let u3 := inst579 u2
  change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry+582 := by
    change u2.rip+3 = _
    rw [p2,BitVec.add_assoc];rfl
  have check : Cc.ne.eval u3.flags = decide (z.flags &&& 6 ≠ 6) := by
    change Cc.ne.eval (Flags.sub .d (Value.trunc .d (Value.trunc .d (Value.trunc .d
      (s.mem.readSize .q (s.regs.rsp+16)) &&& 6))) 6 u2.flags) = _
    rw [flagRead e h]
    simp only [Value.trunc,Size.mask,BitVec.and_assoc]
    change Cc.ne.eval (Flags.sub .d (z.flags &&& 6) 6 u2.flags) = _
    exact branch_d _ _ _ (by simp only [Value.trunc,Size.mask,BitVec.and_assoc];rfl) rfl
  have r3 := at_inst582 (s := u3) e act.frame act.live p3
  simp only [inst582,check,decide_eq_true_eq] at r3
  by_cases take : z.flags &&& 6 ≠ 6
  · rw [if_pos take] at r3 ⊢
    have canon : canonical (a.b.entry+651) = true :=
      (e.executable _ (e.geometry.site (d := 651) (by rw [size os];decide))).2
    have tgt : u3.rip+2+67 = a.b.entry+651 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r3
    let t := {u3 with rip := a.b.entry+651}
    change Path engine os.profile a.b [⟨u3.rip,2,[]⟩] u3 t at r3
    rw [p3] at r3
    exact ⟨t,r0.append (r1.append (r2.append (r3))),⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.bank⟩
  · rw [if_neg take] at r3 ⊢
    have tgt : u3.rip+2 = a.b.entry+584 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r3
    let t := {u3 with rip := a.b.entry+584}
    change Path engine os.profile a.b [⟨u3.rip,2,[]⟩] u3 t at r3
    rw [p3] at r3
    exact ⟨t,r0.append (r1.append (r2.append (r3))),⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.bank⟩

end Quic.OnAck.X86_64
