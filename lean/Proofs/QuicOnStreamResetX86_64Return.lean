import Proofs.QuicOnStreamResetX86_64Input


namespace Quic.OnStreamReset.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
variable {os : OS} {s t u : Cpu} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.X86_64 (MemoryFrame)
set_option linter.unusedSimpArgs false
variable (c)

open Quic.HeapFree.Registered (Event)

structure Returning (t s : Cpu) : Prop where
  kept : Kept c s
  pc : s.rip = c.d.entry+57
  live : s.ms = none
  sp : s.regs.rsp = c.d.base
  ambient : HeapFree.X86_64.ambient s = HeapFree.X86_64.ambient t
  status : s.regs.rax = 0
  regs : ∀ i, HeapAlloc.X86_64.preserved i → s.regs.get i = t.regs.get i
  saved : s.mem.readSize .q (c.d.base+16) = c.s.regs.rbx
  link : s.mem.readSize .q (c.d.base+24) = c.d.ret
  output : Exact c.resources (StreamResetLocal.X86_64.bytes s.mem)

theorem staleReturn (h : Back c t es) (no : c.d.d.v.answer = 0) :
    Returning c t (tested c t) := by
  have abi : Lookup.X86_64.ABI (invoked c) t := h.run.abi
  refine ⟨Private.kept (after c (t := t) h),?_,abi.1,framePtr c (t := t) h,rfl,?_,?_,
    (reloaded c (t := t) h).1,(reloaded c (t := t) h).2.1,staleResult c (t := t) h no⟩
  · change splitPC c = _;rw [splitPC,if_pos no]
  · exact Option.some.inj h.run.result.1
  · intro i ok
    rcases ok with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem liveReturn (h : Back c t es) {ys : List Event}
    (v : Visit (station os) c.resources (send c t) ys s) :
    Returning c t s := by
  have keep (i : Nat) (hi : i+8 ≤ 32) :
      s.mem.readSize .q (atByte c.d.base i) = t.mem.readSize .q (atByte c.d.base i) := by
    refine (v.memory.read64 _ ?_).trans (savedAgain c t hi)
    intro j hj bad
    exact bad (c.loans.saved (i := i) (j := j) (by cases os <;> change i+j < 32 <;> omega))
  have f : Kept c (send c t) := Private.kept (privateSend c h)
  refine ⟨f.trans (v.memory.weaken fun _ bad => .inr bad),v.pc.trans (resetLink c),
    v.live,?_,v.ambient,v.status,?_,(keep 16 (by decide)).trans (reloaded c (t := t) h).1,
    (keep 24 (by decide)).trans (reloaded c (t := t) h).2.1,v.exactResult⟩
  · rw [v.sp,baseEq]
    change c.d.d.b.low+16+8 = _
    rw [BitVec.add_assoc];rfl
  · intro i ok
    rw [v.regs i ok]
    rcases ok with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end Quic.OnStreamReset.X86_64
