import Proofs.QuicOnAckX86SampleGate
import Proofs.QuicOnAckTimeSet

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

def clockCheckLog (b : Buffers) : List Event :=
  [⟨b.entry+584,7,[(.read,b.arena+208,8)]⟩,
   ⟨b.entry+591,4,[]⟩,
   ⟨b.entry+595,2,[]⟩]

theorem clockCheckScope (e : Loaded l a) : Scoped os.profile a.b (clockCheckLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 584)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.arena+208,8)) (.inl g.clockAccess))) ?_
  refine Scoped.cons (g.observed (d := 591)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 595)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem clockCheck (e : Loaded l a) (h : Sweep a q k m u z s 584) :
    ∃ t, Path engine os.profile a.b (clockCheckLog a.b) s t ∧
      Sweep a q k m u z t (if receivedAt a.b u = -1 then 651 else 597) ∧
      t.regs.rax = receivedAt a.b u := by
  have act := h.active
  let u0 := s
  have g := e.geometry
  have hit := g.clockAccess
  have fit := subvalid g.state hit
  have p0 : u0.rip = a.b.entry+584 := act.pc
  have now : s.mem.readSize .q (s.regs.r15+208) = receivedAt a.b u := by
    erw [act.arena,read_word _ _ fit]
    exact h.bank.stateWord g hit
  have r0 := at_inst584 (s := u0) e act.frame act.live p0
  let u1 := inst584 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,7,[(.read,u0.regs.r15+208,8)]⟩] u0 u1 at r0
  rw [p0,act.arena] at r0
  have p1 : u1.rip = a.b.entry+591 := by
    change u0.rip+7 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst591 (s := u1) e act.frame act.live p1
  let u2 := inst591 u1
  change Path engine os.profile a.b [⟨u1.rip,4,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+595 := by
    change u1.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have check : Cc.e.eval u2.flags = decide (receivedAt a.b u = -1) := by
    change Cc.e.eval (Flags.sub .q (s.mem.readSize .q (s.regs.r15+208)) (-1) s.flags) = _
    rw [sameValue,now]
  have r2 := at_inst595 (s := u2) e act.frame act.live p2
  simp only [inst595,check,decide_eq_true_eq] at r2
  by_cases take : receivedAt a.b u = -1
  · rw [if_pos take] at r2 ⊢
    have canon : canonical (a.b.entry+651) = true :=
      (e.executable _ (e.geometry.site (d := 651) (by rw [size os];decide))).2
    have tgt : u2.rip+2+54 = a.b.entry+651 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r2
    let t := {u2 with rip := a.b.entry+651}
    change Path engine os.profile a.b [⟨u2.rip,2,[]⟩] u2 t at r2
    rw [p2] at r2
    exact ⟨t,r0.append (r1.append (r2)),⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.bank⟩,now⟩
  · rw [if_neg take] at r2 ⊢
    have tgt : u2.rip+2 = a.b.entry+597 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r2
    let t := {u2 with rip := a.b.entry+597}
    change Path engine os.profile a.b [⟨u2.rip,2,[]⟩] u2 t at r2
    rw [p2] at r2
    exact ⟨t,r0.append (r1.append (r2)),⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.bank⟩,now⟩

end Quic.OnAck.X86_64
