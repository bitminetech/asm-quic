import Proofs.QuicOnMaxStreamDataRISCV64Child


noncomputable section
namespace Quic.OnMaxStreamData.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnMaxStreamData.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

structure Epilogue (a : Invocation) (m : Bytes) (s : RAMMachine) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes a s) m
  spill : Spill (saveBase (buffers a)) (saved a) (bytes a s)
  sp : HasWord s 2 (frameBase (buffers a))

variable {m : Bytes}

theorem Epilogue.atPC (c : Epilogue a m s) (e : Loaded load a) {off : Nat}
    (pc : s.regs.get? .PC = some (address (buffers a).entry off)) : At (a := a) load s off :=
  ⟨by rwa [← e.entry], c.frame.1⟩

structure Resumed (a : Invocation) (s : RAMMachine) : Prop where
  base : Epilogue a (bytes a s) s
  pc : s.regs.get? .PC = some (address (buffers a).entry 34)
  status : HasWord s 10 0
  state : HasWord s 9 a.b.state
  output : HasWord s 18 a.b.output
  maximum : HasWord s 19 (BitVec.ofNat 64 a.input.maximum.val)

theorem resumed (e : Loaded load a) (k : Looking a s)
    (d : Quic.PeerStream.RISCV64.Done 0 (nested e k) m t) : Resumed a t := by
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
  have link : a.b.peer.ret = address (buffers a).entry 34 := by
    rw [e.located.resume]
    rfl
  have f := k.frame.1
  have frame : Framed a t := by
    refine ⟨⟨?_,fun i hi => (f.ram i hi).trans (abi.2.2.1 i hi),
      fun i hi => abi.2.2.2 i (f.retains i hi)⟩,?_⟩
    · exact fun r hr => (f.regs r hr).trans (abi.2.1 r (fun bad => hr (.inl bad)))
    · intro v away
      exact (h v ⟨away.1,away.2.1,fun st => away.2.2 (submem e.geometry.innerScratch st)⟩).trans
        (k.frame.2 v away)
  have regs : ∀ j, ¬ volatileReg j → s.regs.get? j = t.regs.get? j := abi.2.1
  refine ⟨⟨frame,fun _ _ => rfl,spill,?_⟩,d.pc.trans (congrArg some link),d.exactStatus,?_,?_,?_⟩
  · change t.regs.get? .x2 = some (frameBase (buffers a))
    rw [← regs _ (by simp [volatileReg,ScratchRegister])]
    have eq : a.b.childSP .linuxRV = frameBase a.b := by unfold Buffers.childSP; rw [← frame_eq]; change frameBase a.b - (0 : Address) = frameBase a.b; bv_omega
    rw [← show a.b.childSP .linuxRV = frameBase (buffers a) from eq]
    exact k.sp
  · change t.regs.get? .x9 = some (a.b.state)
    rw [← regs _ (by simp [volatileReg,ScratchRegister])]


    exact k.state
  · change t.regs.get? .x18 = some (a.b.output)
    rw [← regs _ (by simp [volatileReg,ScratchRegister])]


    exact k.output
  · change t.regs.get? .x19 = some (BitVec.ofNat 64 a.input.maximum.val)
    rw [← regs _ (by simp [volatileReg,ScratchRegister])]


    exact k.maximum

end Quic.OnMaxStreamData.RISCV64
