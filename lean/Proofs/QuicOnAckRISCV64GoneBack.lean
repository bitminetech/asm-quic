import Proofs.QuicOnAckRISCV64GoneExecute
import Proofs.QuicOnAckOverlay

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

structure GoneBack (a : Invocation) (m : Bytes) (slots : List (Nat × Address)) (v : Address)
    (s t : RAMMachine) : Prop where
  frame : CallFrame a t
  bank : Installed .linuxRV a.b (overlay a.b m (bytes a t)) (bytes a t) slots
  effect : Retired a.b v.toNat m (overlay a.b m (bytes a t))
  pc : t.regs.get? .PC = some (resume a.b .retire)
  sp : HasWord t 2 (a.b.fp .linuxRV)
  regs : ∀ r, ¬ RecordGone.RISCV64.scratchReg r → s.regs.get? r = t.regs.get? r

theorem AtGone.back (h : AtGone a m slots v s) (e : Loaded l a)
    {b : RecordGone.RISCV64.Invocation} (ctx : GoneContext a s b)
    {z : RecordGone.RISCV64.Deployment (a.calls (Call.retire.index .linuxRV)) b} {log}
    (done : RecordGone.RISCV64.Completed b z log t) :
    GoneBack a m slots v s t ∧ log.count ≤ 160 + 6 * (2240 + 2448 * a.b.extent) := by
  have bound := done.limit
  rw [ctx.storage] at bound
  refine ⟨?_,bound⟩
  have effect := done.result
  unfold RecordGone.RISCV64.arena RecordGone.RISCV64.input RecordGone.RISCV64.bytes at effect
  rw [ctx.storage,ctx.initial,ctx.physical] at effect
  have ev := done.abi
  have w := ev.writes
  unfold RecordGone.RISCV64.bytes at w
  rw [ctx.storage,ctx.initial,ctx.physical] at w
  have pc := ev.pc
  rw [ctx.storage] at pc
  have regs := ev.regs
  rw [ctx.initial] at regs
  have g := e.geometry
  have loan := goneLoan g
  have changeBytes : Changed .linuxRV a.b (RecordGone.Registered.totalSize .linuxRV)
      (bytes a s) (bytes a t) := by
    intro j data stack
    have outside : ¬ RecordGone.Registered.mutable .linuxRV (goneBuffers .linuxRV a.b) j :=
      fun hit => hit.elim data (fun z => stack (RecordGone.Registered.stack_in z))
    exact w _ outside
  have bank := h.bank.dropGone.child g loan changeBytes
  have result := h.bank.retired g effect
  have frame : CallFrame a t := by
    have foot := ev.footprint
    have retains := ev.retains
    rw [ctx.footprint,ctx.initial] at foot
    rw [ctx.initial] at retains
    refine ⟨fun j out => (h.frame.regs _ out).trans (regs _ ?_),
      fun j hit => (h.frame.ram _ hit).trans (foot _ hit),h.frame.retains.trans retains,?_⟩
    · intro bad
      apply out
      simp only [RecordGone.RISCV64.scratchReg,List.mem_cons,List.not_mem_nil,or_false] at bad
      rcases bad with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [duringCall,volatileReg,ScratchRegister]
    intro j member prior
    by_cases eq : j = .x25
    · subst j
      rw [← regs _ (by unfold RecordGone.RISCV64.scratchReg;decide)]
      exact h.frame.present _ member prior
    apply ev.scratch
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | decide | contradiction
  refine ⟨frame,bank,result,pc,?_,regs⟩
  change t.regs.get? .x2 = some _
  rw [← regs _ (by unfold RecordGone.RISCV64.scratchReg;decide)]
  simpa [childSP,Profile.stack] using h.sp

end Quic.OnAck.RISCV64
