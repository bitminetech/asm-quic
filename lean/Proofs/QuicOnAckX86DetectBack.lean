import Proofs.QuicOnAckX86DetectExecute
import Proofs.QuicOnAckAfterDetector

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots : List (Nat × Address)} {v : Address}
open Quic.StreamFree.Registered (readsImage)

variable {t : Cpu}
open Quic.StreamAdvance.X86_64 (MemoryFrame bytes_address)

structure DetectBack (a : Invocation os) (m : Bytes) (slots : List (Nat × Address)) (v : Address)
    (s t : Cpu) : Prop where
  frame : Framed a t
  bank : Installed os.profile a.b (overlay a.b m (bytes t.mem)) (bytes t.mem) slots
  pc : t.rip = resume a.b .detect
  sp : t.regs.rsp = a.b.fp os.profile
  live : t.ms = none
  direction : t.flags.df = false
  saved : HeapFree.X86_64.ambient t = HeapFree.X86_64.ambient s
  regs : ∀ r, HeapFree.X86_64.preserved r → t.regs.get r = s.regs.get r

theorem AtDetect.back (h : AtDetect a m slots v s) (e : Loaded l a)
    {z : DetectEnv a} {x : DetectLoss.Expected.Input} {r : DetectLoss.Registered.Ring}
    {b : DetectLoss.Machine.X86_64.Invocation os} {log}
    (done : Detection z x r s b log t) : DetectBack a m slots v s t := by
  have ctx := done.context.toDetectContext
  have ev := done.completed.abi
  have w := ev.writes
  rw [ctx.storage,ctx.initial] at w
  have pc := ev.pc
  rw [ctx.storage] at pc
  have regs := ev.regs
  rw [ctx.initial] at regs
  have g := e.geometry
  have loan := detectLoan g
  have changeBytes : Changed os.profile a.b (DetectLoss.Registered.totalSize os.profile)
      (bytes s.mem) (bytes t.mem) := by
    intro j data stack
    have outside : ¬ DetectLoss.Registered.mutable os.profile (detectBuffers os.profile a.b) j :=
      fun hit => hit.elim data (fun z => stack (DetectLoss.Registered.stack_in z))
    exact (bytes_address _ j).trans ((congrArg UInt8.ofBitVec
      (w j outside)).trans (bytes_address _ j).symm)
  have bank := h.bank.drop.drop.child g loan changeBytes
  have frame : Framed a t := Framed.extend (t := t) h.frame (MemoryFrame.weaken w (fun j hit =>
    hit.imp_right fun z => submem (detectWriteSpan g) z))
  have sp := ev.sp
  rw [ctx.initial,h.sp,childSP,show os.profile.stack = 8 by cases os <;> rfl] at sp
  have ret : (detectBuffers os.profile a.b).ret = resume a.b .detect := by cases os <;> rfl
  have saved := ev.other
  rw [ctx.initial] at saved
  refine ⟨frame,bank,pc.trans ret,?_,ev.live,?_,saved,regs⟩
  · exact sp.trans (BitVec.sub_add_cancel _ _)
  exact (congrArg Prod.fst saved).trans h.direction

end Quic.OnAck.X86_64
