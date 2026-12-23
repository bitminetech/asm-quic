import Proofs.QuicHpCoreBytes
import Proofs.AsmCrypto.AES128CTR.X86WrapperBaseline
import Proofs.AsmCrypto.X86_64.PlatformFrame

namespace Quic.HpCore.X86_64
open Quic.HpMask
open Crypto.AES128CTR.X86_64
open Crypto.Baseline (Region)
open X86 Crypto.X86_64

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

variable {base : BitVec 64}

theorem platform {s t : Cpu} {a : Crypto.Baseline.Authority} {trace}
    (run : CtrNativeRun base a s trace t) : platformState t = platformState s := by
  induction run with
  | nil => rfl
  | @step s t r i events data live _ form _ _ _ ih =>
    refine ih.trans ?_
    cases form with
    | scalar leaf => exact scalar_platform_frame _ _ leaf
    | call disp shape =>
      rw [shape]
      simp [step, Cpu.stopped, live]
      split <;> first | rfl | simp [Cpu.halt, live, platformState]
    | select shape | lastRound shape | complement _ shape =>
      rw [shape]
      simp [step, Cpu.stopped, live, Cpu.setReg, Cpu.setRip, Cpu.writeOperand, platformState]

structure ChildResult (c : WrapperInvocation base) (t : Cpu) : Prop where
  abi : WrapperResult c t
  platform : platformState t = platformState c.cpu
  status : t.regs.get .rax = 0#64
  bytes : ∀ i : Fin 16, t.mem.read (c.cpu.regs.get .rcx + 24#64 + BitVec.ofNat 64 i.val) =
    (block c.key c.counter)[i].toBitVec
  frame : ∀ p, ¬(wrapperAllocation c.cpu).Contains p →
    ¬(⟨c.cpu.regs.get .rcx + 8#64, 32⟩ : Region).Contains p →
      t.mem.read p = c.cpu.mem.read p

theorem child (c : WrapperInvocation base) (zeros : c.input = zeroInput)
    (capacity : c.capacity = 40) :
    ∃ t, CtrNativeRun base c.authority c.cpu (wrapperEvents c) t ∧
      (wrapperEvents c).length ≤ c.bound ∧ ChildResult c t := by
  have room : Crypto.Reference.aes128CtrRequired c.input ≤ c.capacity := by
    rw [zeros, capacity]
    decide +kernel
  have reference : c.reference = (0, some (encrypted c.key c.counter)) := by
    unfold WrapperInvocation.reference
    rw [zeros, capacity, linkedReference]
  obtain ⟨t, run, bound, abi, frame⟩ := wrapper_success_serial c room
  obtain ⟨_, _, encoded⟩ := abi.output _ (congrArg Prod.snd reference)
  refine ⟨t, run, bound, abi, platform run, ?_, ?_, ?_⟩
  · rw [abi.status, reference]
  · intro i
    exact payload (byteView t.mem) _ _ _ encoded i
  · intro p outside unchanged
    apply frame p outside
    unfold WrapperInvocation.written
    rw [if_neg (Nat.not_lt_of_le room), zeros]
    exact unchanged

end Quic.HpCore.X86_64
