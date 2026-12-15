import Proofs.QuicOnStreamResetARM64Input


namespace Quic.OnStreamReset.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
variable {os : OS} {s t u : State} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.ARM64 (MemoryFrame spAligned_of_mod)
open Quic.Lookup.ARM64 (reg)
variable (c)

open Quic.HeapFree.Registered (Event)

structure Returning (t s : State) : Prop where
  kept : Kept c s
  pc : s.pc = c.d.entry+64
  live : s.status = .Running
  sp : s.sp = t.sp
  vectors : s.vregs = t.vregs
  status : reg s 0 = 0
  regs : ∀ i : BitVec 5, 18 ≤ i.toNat → i ≠ 30#5 → s.regs.read i = t.regs.read i
  fp : s.mem.read64 c.d.base = reg c.s 29
  lr : s.mem.read64 (c.d.base+8) = c.d.ret
  output : Exact c.resources (StreamResetLocal.ARM64.bytes s.mem)

theorem staleReturn (h : Back c t es) (no : c.d.d.v.answer = 0) :
    Returning c t (tested c t) := by
  have abi : Lookup.ARM64.ABI (invoked c) t := h.run.abi
  have z : reg t 0 = 0 := Option.some.inj h.run.result.1
  refine ⟨Private.kept (after c (t := t) h),?_,abi.1,rfl,rfl,?_,?_,(reloaded c (t := t) h).1,
    (reloaded c (t := t) h).2.1,staleResult c (t := t) h no⟩
  · change splitPC c = _;rw [splitPC,if_pos no]
  · exact z
  · intro i hi _
    simp [tested,pair,State.setPC,State.advancePC,State.writeReg64,RegFile.read,RegFile.write,
      show i ≠ 9#5 by bv_omega]

theorem liveReturn (h : Back c t es) {ys : List Event}
    (v : Visit (station os) c.resources (send c t) ys s) :
    Returning c t s := by
  have keep (i : Nat) (hi : i+8 ≤ 16) :
      s.mem.read64 (atByte c.d.base i) = t.mem.read64 (atByte c.d.base i) := by
    apply v.memory.read64
    intro j hj bad
    exact bad (c.loans.saved (i := i) (j := j) (by cases os <;> change i+j < 48 <;> omega))
  have left := keep 0 (by decide)
  simp only [atByte,BitVec.add_zero] at left
  have f : Kept c (send c t) := Private.kept (after c (t := t) h)
  refine ⟨f.trans (v.memory.weaken fun _ bad => .inr bad),v.pc.trans (resetLink c),
    v.live,v.sp,v.vectors,v.status,?_,left.trans (reloaded c (t := t) h).1,
    (keep 8 (by decide)).trans (reloaded c (t := t) h).2.1,v.exactResult⟩
  intro i hi
  rw [v.regs i hi]
  intro eq
  simp [send,argError,argEvent,argOffset,argState,set,tested,pair,State.setPC,State.advancePC,
    State.writeReg64,RegFile.read,RegFile.write,eq,show i ≠ 0#5 by bv_omega,
    show i ≠ 1#5 by bv_omega,show i ≠ 2#5 by bv_omega,show i ≠ 9#5 by bv_omega]

end Quic.OnStreamReset.ARM64
