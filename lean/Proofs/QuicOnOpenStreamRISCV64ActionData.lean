import Proofs.QuicOnOpenStreamRISCV64ActionCall
import Proofs.QuicOnOpenStreamActionData

noncomputable section
namespace Quic.OnOpenStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem action_values (e : Loaded load a) (k : ActionReady a s) :
    ActionData .linuxRV a.b a.x (fun v => mappedBytes (mapping a s) v 8) :=
  actionData e.geometry (k.held.view.transfer e.geometry e.input) k.staged
    (fun v fit => mappedWord (a := a) (s := s) fit rfl)

theorem actionPC (e : Loaded load a) :
    Action.Registered.continuation a.calls.action = a.b.entry + 112 := by
  have ret := resume e.link e.located e.incoming.1 .action
  exact ret

theorem action_base (e : Loaded load a) : a.calls.action.actualEntry = a.b.action := by
  exact e.located.action.symm

theorem action_stack (k : ActionReady a s) : reg s .x2 = a.b.childSP .linuxRV := by
  have eq : s.regs.get? .x2 = some (frameBase a.b) := k.held.sp
  simp only [reg,eq,Option.getD_some]
  change frameBase a.b = frameBase a.b - 0
  bv_omega

theorem action_key (e : Loaded load a) (k : ActionReady a s) :
    Quic.Action.RISCV64.key a.calls.action (actionInput a s) = actionKey .linuxRV a.b a.x := by
  have v := action_values e k
  have act : s.regs.get? .x10 = some a.b.actions := k.actions
  have arg : s.regs.get? .x11 = some (a.b.appendArg .linuxRV) := k.request
  have dst : s.regs.get? .x12 = some (a.b.output .linuxRV) := k.output
  have regs : reg s .x10 = a.b.actions ∧ reg s .x11 = a.b.appendArg .linuxRV ∧
      reg s .x12 = a.b.output .linuxRV := by simp [reg,act,arg,dst]
  change Action.Registered.Public.mk a.calls.action.actualEntry (reg s .x10) a.b.capacity
    (reg s .x11) (reg s .x12) (reg s .x2) (Action.Registered.continuation a.calls.action)
    (mappedBytes (mapping a s) (Action.Registered.address (reg s .x10) 16) 8).toNat
    (mappedBytes (mapping a s) (Action.Registered.address (reg s .x11) 8) 8).toNat = _
  rw [action_base e,actionPC e,action_stack k,regs.1,regs.2.1,regs.2.2,
    v.count,v.size]
  rfl

end Quic.OnOpenStream.RISCV64
