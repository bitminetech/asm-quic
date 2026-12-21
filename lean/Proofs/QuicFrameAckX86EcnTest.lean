import Proofs.QuicFrameAckX86Reject
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckX86EcnSites
import Proofs.QuicFrameAckX86Prologue

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid wordAt)

def ecnTestLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+610,5,[(.read,workAt b 96,8)]⟩,
   ⟨b.entry+615,2,[]⟩]

theorem ecnTestScope (e : Loaded l a) : Scoped os.profile a.b (ecnTestLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 610)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,workAt a.b 96,8)) (.inr (.inr (.inr (.inl (g.workHit (d := 96) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 615)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem ecnTest (e : Loaded l a) {x : Packet} {delay prior : Nat}
    {rs : List Range} {wire : Wire} {u0 : Cpu}
    (kind : x.q.kind = 2 ∨ x.q.kind = 3) (h : Gate a x delay 0 prior rs wire u0) :
    ∃ t, Path engine os.profile a.b (ecnTestLog os a.b) u0 t ∧
      Active a x.q t (if x.ecn then 617 else 671) ∧
      bytes t.mem = bytes u0.mem ∧
      t.regs.rbp = pointer a.b x wire ∧
      t.regs.r12 = packetEnd a.b := by
  have g := e.geometry
  have act : Active a x.q u0 610 := h.live
  have top : wordAt (bytes u0.mem) (workAt a.b 96) = x.q.kind := h.bank.work.value 96 x.q.kind (by simp [retained])
  have loc : u0.regs.r14+96 = workAt a.b 96 := congrArg (fun x : Address => x+96) act.work
  have load : u0.mem.readSize .q (u0.regs.r14+96) = x.q.kind := by
    rw [loc,read_word _ _ (g.workFit (d := 96) (by decide)),top]
  have p0 := act.pc
  have r0 := at_inst610 (s := u0) e act.frame act.live p0
  simp [observe,p0,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨a.b.entry+610,5,[(.read,u0.regs.r14+96,8)]⟩] u0 (inst610 u0) at r0
  rw [loc] at r0
  let u1 := inst610 u0
  have p1 : u1.rip = a.b.entry+615 := by
    change u0.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst615 (s := u1) e act.frame act.live p1
  simp only [observe,p1] at r1
  have test : Cc.ne.eval u1.flags = decide (x.q.kind ≠ 3) := by
    change Cc.ne.eval (Flags.sub .q (u0.mem.readSize .q (u0.regs.r14+96)) 3 u0.flags) = _
    rw [load]
    rcases kind with k|k <;> rw [k] <;> simp [Cc.eval,Flags.sub,Flags.fromResult,Value.trunc_q] <;> try rfl
  simp only [inst615,test,decide_eq_true_eq] at r1
  simp only [Packet.ecn,beq_iff_eq]
  by_cases take : x.q.kind ≠ 3
  · rw [if_pos take] at r1
    rw [if_neg take]
    have canon : canonical (a.b.entry+671) = true :=
      (e.executable _ (g.site (d := 671) (by rw [size os];decide))).2
    have tgt : u1.rip+2+54 = a.b.entry+671 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r1
    exact ⟨_,r0.append (r1),⟨act.frame,rfl,act.sp,act.arena,act.work,act.space,act.connection,act.live,act.direction,act.ambient⟩,rfl,
      h.cursor,h.stop⟩
  · rw [if_neg take] at r1
    rw [if_pos (Decidable.byContradiction take)]
    have tgt : u1.rip+2 = a.b.entry+617 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    erw [tgt] at r1
    exact ⟨_,r0.append (r1),⟨act.frame,rfl,act.sp,act.arena,act.work,act.space,act.connection,act.live,act.direction,act.ambient⟩,rfl,
      h.cursor,h.stop⟩

end Quic.FrameAck.X86_64
