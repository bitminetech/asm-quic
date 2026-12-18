import Proofs.QuicOnResetStreamRISCV64LimitFrame


noncomputable section
namespace Quic.OnResetStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnResetStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

structure Assessed (a : Invocation) (s : RAMMachine) (off : Nat) : Prop where
  base : Epilogue a (bytes a s) s
  pc : s.regs.get? .PC = some (address (buffers a).entry off)
  status : HasWord s 10 0
  state : HasWord s 9 a.b.state
  output : HasWord s 18 a.b.output
  inputAddr : HasWord s 19 a.b.request
  ptr : HasWord s 20 (pointer a.input)
  owner : HasWord s 21 (connection a.input)

theorem assessed {m : Bytes} (e : Loaded load a) (k : Limiting a m s)
    (nz : (resolved a.input).offset ≠ 0)
    (same : PeerStream.Registered.Agree a.b.extent (view m a.b.state) (resolved a.input).arena)
    (slot : wordAt m (a.b.output+8) = selected a.input)
    (d : Limited a s t) :
    Assessed a t 82 ∧ CheckedLimits a.input (bytes a t) := by
  obtain ⟨frame,spill,checked⟩ := d.effects e k nz same slot
  have keep := d.protectedRam.1
  refine ⟨⟨⟨frame,fun _ _ => rfl,spill,?_⟩,d.pc,d.status,?_,?_,?_,?_,?_⟩,checked⟩
  · change t.regs.get? .x2 = some (frameBase (buffers a))
    rw [← keep _ (by simp [ScratchRegister]),child_stack a]
    exact k.sp
  · change t.regs.get? .x9 = some (a.b.state)
    rw [← keep _ (by simp [ScratchRegister])]
    exact k.state
  · change t.regs.get? .x18 = some (a.b.output)
    rw [← keep _ (by simp [ScratchRegister])]
    exact k.output
  · change t.regs.get? .x19 = some (a.b.request)
    rw [← keep _ (by simp [ScratchRegister])]
    exact k.inputAddr
  · change t.regs.get? .x20 = some (pointer a.input)
    rw [← keep _ (by simp [ScratchRegister])]
    exact k.ptr
  · change t.regs.get? .x21 = some (connection a.input)
    rw [← keep _ (by simp [ScratchRegister])]
    exact k.connAddr

end Quic.OnResetStream.RISCV64
