import Proofs.QuicFrameAckX86PairParsed
import Proofs.QuicFrameAckX86Loop
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckX86PairSites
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

def loopGateLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+390,6,[(.read,cell os.profile b 8,8)]⟩,
   ⟨b.entry+396,6,[]⟩]

theorem loopGateScope (e : Loaded l a) : Scoped os.profile a.b (loopGateLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 390)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 8,8)) (.inr (.inr (.inr (.inr (g.frameRead (d := 8) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 396)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

structure Gate (a : Invocation os) (x : Packet) (delay count prior : Nat)
    (rs : List Range) (wire : Wire) (s : Cpu) : Prop where
  live : Active a x.q s (if count = 0 then 610 else 402)
  bank : Working os.profile a.b (bytes a.initial.mem) (bytes s.mem)
    (loopSlots a count prior rs.length) (rows rs ++ retained x delay)
  segment : Segment a.b (bytes a.initial.mem) (pointer a.b x wire) (packetEnd a.b) wire
  cursor : s.regs.rbp = pointer a.b x wire
  stop : s.regs.r12 = packetEnd a.b
  bounded : count < 2^62
  ordered : Prefix x.wire.length x.nextPN.toNat prior rs wire

theorem loopSlotAway (a : Invocation os) (count prior index : Nat) :
    ∀ j ∈ (loopSlots a count prior index).map Prod.fst, 88 ≤ j ∨ j+8 ≤ 32 := by
  intro j hj
  simp [loopSlots,held,saved] at hj
  omega

variable {x : Packet} {delay count prior : Nat} {rs : List Range} {wire : Wire} {u0 : Cpu}

theorem loopGate (e : Loaded l a) (h : Loop a x delay count prior rs wire u0) :
    ∃ t, Path engine os.profile a.b (loopGateLog os a.b) u0 t ∧ Gate a x delay count prior rs wire t := by
  have act := h.live
  have cap := h.bounded
  have nz : (BitVec.ofNat 64 count = 0) ↔ count = 0 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  have loc : u0.regs.rsp+8 = cell os.profile a.b 8 := by rw [act.sp];rfl
  have num : u0.mem.readSize .q (u0.regs.rsp+8) = BitVec.ofNat 64 count := by
    rw [loc,read_word _ _ (e.geometry.frameFit (d := 8) (by cases os <;> decide))]
    exact h.bank.bank.value 8 _ (by simp [loopSlots])
  have p0 := act.pc
  have r0 := at_inst390 (s := u0) e act.frame act.live p0
  simp [observe,p0,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨a.b.entry+390,6,[(.read,u0.regs.rsp+8,8)]⟩] u0 (inst390 u0) at r0
  rw [loc] at r0
  let u1 := inst390 u0
  have p1 : u1.rip = a.b.entry+396 := by
    change u0.rip+6 = _
    rw [p0,BitVec.add_assoc];rfl
  have check : Cc.e.eval u1.flags = decide (count = 0) := by
    change Cc.e.eval (Flags.sub .q (u0.mem.readSize .q (u0.regs.rsp+8)) 0 u0.flags) = _
    simp only [num,Cc.eval,Flags.sub,Flags.fromResult,Value.isZero,Value.trunc_q,Flags.subResult]
    exact Bool.eq_iff_iff.mpr (by simp;exact nz)
  have r1 := at_inst396 (s := u1) e act.frame act.live p1
  simp only [inst396,check,decide_eq_true_eq,observe] at r1
  by_cases zero : count = 0
  · rw [if_pos zero] at r1
    have canon : canonical (a.b.entry+610) = true :=
      (e.executable _ (e.geometry.site (d := 610) (by rw [size os];decide))).2
    have tgt : u1.rip+6+208 = a.b.entry+610 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r1
    rw [p1] at r1
    refine ⟨_,r0.append (r1),?_,h.bank,h.segment,h.cursor,h.stop,h.bounded,h.ordered⟩
    rw [if_pos zero]
    exact ⟨act.frame,rfl,act.sp,act.arena,act.work,act.space,act.connection,act.live,act.direction,act.ambient⟩
  · rw [if_neg zero] at r1
    have tgt : u1.rip+6 = a.b.entry+402 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    erw [tgt] at r1
    rw [p1] at r1
    refine ⟨_,r0.append (r1),?_,h.bank,h.segment,h.cursor,h.stop,h.bounded,h.ordered⟩
    rw [if_neg zero]
    exact ⟨act.frame,rfl,act.sp,act.arena,act.work,act.space,act.connection,act.live,act.direction,act.ambient⟩

end Quic.FrameAck.X86_64
