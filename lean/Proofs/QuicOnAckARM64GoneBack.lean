import Proofs.QuicOnAckARM64GoneExecute
import Proofs.QuicOnAckOverlay

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots : List (Nat × Address)} {v : Address}
open Quic.StreamFree.Registered (readsImage)

variable {t : Arm64.State}
open Quic.StreamAdvance.ARM64 (MemoryFrame bytes_address)

structure GoneBack (a : Invocation os) (m : Bytes) (slots : List (Nat × Address)) (v : Address)
    (s t : Arm64.State) : Prop where
  frame : Framed a t
  bank : Installed os.profile a.b (overlay a.b m (bytes t.mem)) (bytes t.mem) slots
  effect : Retired a.b v.toNat m (overlay a.b m (bytes t.mem))
  pc : t.pc = resume a.b .retire
  sp : t.sp = a.b.fp os.profile
  live : t.status = .Running
  saved : t.vregs = s.vregs
  regs : ∀ j : BitVec 5, 18 ≤ j.toNat → t.regs.read j = s.regs.read j

theorem AtGone.back (h : AtGone a m slots v s) (e : Loaded l a)
    {b : RecordGone.ARM64.Invocation os} (ctx : GoneContext a s b)
    {z : RecordGone.ARM64.Deployment (a.calls (Call.retire.index os.profile)) b} {log}
    (done : RecordGone.ARM64.Completed b z log t) :
    GoneBack a m slots v s t ∧ log.count ≤ 160 + 6 * (2240 + 2448 * a.b.extent) := by
  have bound := done.limit
  rw [ctx.storage] at bound
  refine ⟨?_,bound⟩
  have effect := done.result
  unfold RecordGone.ARM64.arena RecordGone.ARM64.input at effect
  rw [ctx.storage,ctx.initial] at effect
  have ev := done.abi
  have w := ev.writes
  rw [ctx.storage,ctx.initial] at w
  have pc := ev.pc
  rw [ctx.storage] at pc
  have regs := ev.regs
  rw [ctx.initial] at regs
  have g := e.geometry
  have loan := goneLoan g
  have changeBytes : Changed os.profile a.b (RecordGone.Registered.totalSize os.profile)
      (bytes s.mem) (bytes t.mem) := by
    intro j data stack
    have outside : ¬ RecordGone.Registered.mutable os.profile (goneBuffers os.profile a.b) j :=
      fun hit => hit.elim data (fun z => stack (RecordGone.Registered.stack_in z))
    exact (bytes_address _ j).trans ((congrArg UInt8.ofBitVec
      (w.outside j outside)).trans (bytes_address _ j).symm)
  have bank := h.bank.dropGone.child g loan changeBytes
  have result := h.bank.retired g effect
  have frame : Framed a t := Framed.extend (t := t) h.frame (MemoryFrame.weaken w (fun j hit =>
    hit.imp_right fun z => submem (goneWriteSpan g) z))
  have sp := ev.sp
  rw [ctx.initial,h.sp,childSP,show os.profile.stack = 0 by cases os <;> rfl] at sp
  have ret : (goneBuffers os.profile a.b).ret = resume a.b .retire := by cases os <;> rfl
  have saved := ev.vec
  rw [ctx.initial] at saved
  refine ⟨frame,bank,result,pc.trans ret,?_,ev.live,saved,regs⟩
  · simpa using sp

end Quic.OnAck.ARM64
