import Proofs.QuicFrameStreamRISCV64Child


noncomputable section
namespace Quic.FrameStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

variable {m : Bytes}

structure Resumed (a : Invocation) (x : Header) (s : RAMMachine) : Prop where
  base : Epilogue a (bytes a s) s
  pc : s.regs.get? .PC = some (address (buffers a).entry 190)
  status : HasWord s 10 0
  output : HasWord s 19 (a.b.output)
  next : HasWord s 21 (BitVec.ofNat 64 x.next)

theorem resumed (e : Loaded load a) {x : Header} (o : Owned a.input) (k : Looking a x s)
    (d : Quic.OnStreamFrame.RISCV64.Done 0 (nested e o k) m t) : Resumed a x t := by
  have h : AfterCall .linuxRV a.b (bytes a s) (bytes a t) := d.frame.2
  have spill : Spill (saveBase (buffers a)) (saved a) (bytes a t) := by
    intro j hj
    apply Eq.trans _ (k.spill j hj)
    apply h.word e.geometry (save_cell e j hj)
    rw [save_address e j hj]
    unfold saveBase

    rw [frame_eq (buffers a)]
    exact Nat.le_add_right _ _
  have abi := d.abi
  have link : a.b.inner.ret = address (buffers a).entry 190 := by
    rw [e.geometry.receiverReturn]
    rfl
  have f := k.frame.1
  have frame : Framed a t := by
    refine ⟨⟨?_,fun i hi => (f.ram i hi).trans (abi.2.2.1 i (.inl hi)),
      fun i hi => abi.2.2.2 i (f.retains i hi)⟩,?_⟩
    · exact fun r hr => (f.regs r hr).trans (abi.2.1 r (fun bad => hr (.inl bad)))
    · intro v away
      exact (h v ⟨away.1,away.2.1,fun st => away.2.2 (submem e.geometry.innerScratch st)⟩).trans
        (k.frame.2 v away)
  have regs : ∀ j, ¬ volatileReg j → s.regs.get? j = t.regs.get? j := abi.2.1
  refine ⟨⟨frame,fun _ _ => rfl,spill,?_⟩,d.pc.trans (congrArg some link),d.exactStatus,?_,?_⟩
  · change t.regs.get? .x2 = some (frameBase (buffers a))
    rw [← regs _ (by simp [volatileReg,ScratchRegister])]
    have eq : a.b.childSP .linuxRV = frameBase a.b := by unfold Buffers.childSP; rw [← frame_eq]; change frameBase a.b - (0 : Address) = frameBase a.b; bv_omega
    rw [← show a.b.childSP .linuxRV = frameBase (buffers a) from eq]
    exact k.sp
  · change t.regs.get? .x19 = some a.b.output
    rw [← regs _ (by simp [volatileReg,ScratchRegister])]
    exact k.output
  · change t.regs.get? .x21 = some (BitVec.ofNat 64 x.next)
    rw [← regs _ (by simp [volatileReg,ScratchRegister])]
    exact k.next

end Quic.FrameStream.RISCV64
