import Proofs.QuicOnOpenStreamRISCV64Created
import Proofs.QuicOnOpenStreamRISCV64Precise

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

variable {es : List Event} {m : Bytes}

theorem child_control (e : Loaded load a) (k : CreationReady a s) (active : a.x.Active)
    (w : StreamNew.Registered.Completed Quic.StreamNew.RISCV64.machine.model a.calls.create (child e k active) es t)
    (view : View a.b (bytes a t) m) : Control a m t := by
  have h := child_frame e k active w
  have spill := child_spill e k (t := t) h
  have d := Quic.StreamNew.RISCV64.precise_return (create_loaded e k active) w
  have abi := d.abi
  have f := k.held.frame.1
  have frame : Framed a t := by
    refine ⟨⟨?_,fun i hi => (f.ram i hi).trans (abi.2.2.1 i hi),
      fun i hi => abi.2.2.2 i (f.retains i hi)⟩,?_⟩
    · exact fun r hr => (f.regs r hr).trans (abi.2.1 r (fun bad => hr (.inl bad)))
    · exact fun v away => (h v (e.geometry.outsideCreate away)).trans (k.held.frame.2 v away)
  have regs : ∀ j, ¬ StreamNew.RISCV64.volatileReg j → s.regs.get? j = t.regs.get? j := abi.2.1
  refine ⟨frame,view,spill,?_,?_,?_,?_⟩
  · change t.regs.get? .x2 = some (frameBase a.b)
    rw [← regs _ (by simp [StreamNew.RISCV64.volatileReg,ScratchRegister])]
    exact k.held.sp
  · change t.regs.get? .x18 = some (a.b.state)
    rw [← regs _ (by simp [StreamNew.RISCV64.volatileReg,ScratchRegister])]
    exact k.held.state
  · change t.regs.get? .x19 = some (a.b.actions)
    rw [← regs _ (by simp [StreamNew.RISCV64.volatileReg,ScratchRegister])]
    exact k.held.actions
  · change t.regs.get? .x21 = some (a.b.event)
    rw [← regs _ (by simp [StreamNew.RISCV64.volatileReg,ScratchRegister])]
    exact k.held.event

end Quic.OnOpenStream.RISCV64
