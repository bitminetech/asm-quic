import Proofs.QuicHpCoreBytes
import Proofs.AsmCrypto.AES128CTR.ARM64WrapperBaseline

namespace Quic.HpCore.ARM64
open Quic.HpMask
open Crypto.AES128CTR.ARM64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

variable {base : BitVec 64}

structure ChildResult (c : WrapperInvocation base) (t : Arm64.State) : Prop where
  abi : WrapperResult c t
  status : t.readReg64 .x0 = 0#64
  bytes : ∀ i : Fin 16, t.mem.read8 (c.cpu.readReg64 .x3 + 24#64 + BitVec.ofNat 64 i.val) =
    (block c.key c.counter)[i].toBitVec
  frame : ∀ p, ¬(wrapperStackRegion c.cpu).Contains p →
    ¬(⟨c.cpu.readReg64 .x3 + 8#64, 32⟩ : Region).Contains p →
      t.mem.cells p = c.cpu.mem.cells p

theorem child (c : WrapperInvocation base) (zeros : c.input = zeroInput)
    (capacity : c.capacity = 40) :
    ∃ t, ScopedReturn base c.scope c.cpu t (wrapperSuccessEvents c.cpu) ∧
      (wrapperSuccessEvents c.cpu).length ≤ c.bound ∧ ChildResult c t := by
  have room : Crypto.Reference.aes128CtrRequired c.input ≤ c.capacity := by
    rw [zeros, capacity]
    decide +kernel
  have reference : c.reference = (0, some (encrypted c.key c.counter)) := by
    unfold WrapperInvocation.reference
    rw [zeros, capacity, linkedReference]
  obtain ⟨t, run, bound, abi, frame⟩ := wrapper_success_serial c room
  obtain ⟨_, _, encoded⟩ := abi.output _ (congrArg Prod.snd reference)
  refine ⟨t, run, bound, abi, ?_, ?_, ?_⟩
  · rw [abi.status, reference]
  · intro i
    exact payload t.mem _ _ _ encoded i
  · intro p outside unchanged
    apply frame p outside
    have count : inputCount c.cpu = 16#64 := by
      have h := c.inputEncoding.count
      rw [zeros] at h
      exact h
    unfold wrapperWritten
    rw [count]
    exact unchanged

end Quic.HpCore.ARM64
