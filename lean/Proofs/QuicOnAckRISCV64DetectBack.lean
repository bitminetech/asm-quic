import Proofs.QuicOnAckRISCV64DetectExecute
import Proofs.QuicOnAckAfterDetector

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots : List (Nat × Address)} {v : Address}
open Quic.StreamFree.Registered (readsImage)

variable {t : RAMMachine}

structure DetectBack (a : Invocation) (m : Bytes) (slots : List (Nat × Address)) (v : Address)
    (s t : RAMMachine) : Prop where
  frame : CallFrame a t t
  bank : Installed .linuxRV a.b (overlay a.b m (bytes a t)) (bytes a t) slots
  pc : t.regs.get? .PC = some (resume a.b .detect)
  sp : HasWord t 2 (a.b.fp .linuxRV)
  regs : ∀ r, ¬ DetectLoss.Machine.RISCV64.scratchReg r → s.regs.get? r = t.regs.get? r

theorem AtDetect.back (h : AtDetect a m slots v s) (e : Loaded l a)
    {z : DetectEnv a} {x : DetectLoss.Expected.Input} {r : DetectLoss.Registered.Ring}
    {b : DetectLoss.Machine.RISCV64.Invocation} {log}
    (done : Detection z x r s b log t) : DetectBack a m slots v s t := by
  have ctx := done.context.toDetectContext
  have ev := done.completed.abi
  have w := ev.writes
  unfold DetectLoss.Machine.RISCV64.bytes at w
  rw [ctx.storage,ctx.initial,ctx.physical] at w
  have pc := ev.pc
  rw [ctx.storage] at pc
  have regs := ev.regs
  rw [ctx.initial] at regs
  have g := e.geometry
  have loan := detectLoan g
  have changeBytes : Changed .linuxRV a.b (DetectLoss.Registered.totalSize .linuxRV)
      (bytes a s) (bytes a t) := by
    intro j data stack
    have outside : ¬ DetectLoss.Registered.mutable .linuxRV (detectBuffers .linuxRV a.b) j :=
      fun hit => hit.elim data (fun z => stack (DetectLoss.Registered.stack_in z))
    exact w _ outside
  have bank := h.bank.drop.drop.child g loan changeBytes
  have frame : CallFrame a t t := by
    have foot := ev.footprint
    have retains := ev.retains
    rw [ctx.footprint,ctx.initial] at foot
    rw [ctx.initial] at retains
    refine ⟨fun j out => (h.frame.regs _ out).trans (regs _ ?_),
      fun j hit => (h.frame.ram _ hit).trans (foot _ hit),h.frame.retains.trans retains,?_⟩
    · intro bad
      apply out
      simp only [DetectLoss.Machine.RISCV64.scratchReg,List.mem_cons,List.not_mem_nil,or_false] at bad
      rcases bad with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [duringCall,volatileReg,ScratchRegister]
    exact fun _ _ prior => prior
  refine ⟨frame,bank,pc,?_,regs⟩
  change t.regs.get? .x2 = some _
  rw [← regs _ (by unfold DetectLoss.Machine.RISCV64.scratchReg;decide)]
  simpa [childSP,Profile.stack] using h.sp

end Quic.OnAck.RISCV64
