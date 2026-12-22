import Proofs.QuicHkdfExtractRISCV64Fixed
import Proofs.QuicExpandLabelRISCV64Child

namespace Quic.ExpandLabel.RISCV64.ABI
open Crypto.RISCV64 Crypto.Reference
open Crypto.HMACSHA256.RISCV64
open Crypto.HKDFSHA256.RISCV64
open Crypto.HKDFSHA256 (ExpandBuffers)
open Quic.HkdfExtract.RISCV64.ABI

set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
variable {base : Addr} {s t u : CPU} {xs : List (List Access)} {r : Reg}
variable {b : ExpandBuffers} {prk msg : ByteList} {n j : Nat}

theorem copySafe {pc : Addr} (site : pc = routineAddress base expand + 0x72#64 ∨
    pc = routineAddress base expand + 0x198#64) (hr : r = 3#5 ∨ r = 4#5)
    (src dst : Addr) (length : Nat) : Good base r (copyPayloadEvents pc src dst length) := by
  have cycle (words : Bool) (x y : Addr) (done : Bool) :
      Good base r (copyCycleEvents words (if words then pc else pc + 22#64) x y done) := by
    cases words <;> cases done
    · change (guardAt ((pc + 22#64)-base) r && (guardAt ((pc + 22#64 + 4#64)-base) r && (guardAt ((pc + 22#64 + 4#64 + 4#64)-base) r && (guardAt ((pc + 22#64 + 4#64 + 8#64)-base) r && (guardAt ((pc + 22#64 + 4#64 + 10#64)-base) r && (guardAt ((pc + 22#64 + 4#64 + 12#64)-base) r && (guardAt ((pc + 22#64 + 4#64 + 14#64)-base) r && true))))))) = true
      rcases site with rfl | rfl <;> simp only [routineAddress,BitVec.add_assoc,cancel] <;>
        rcases hr with rfl | rfl <;> decide +kernel
    · change (guardAt ((pc + 22#64)-base) r && true) = true
      rcases site with rfl | rfl <;> simp only [routineAddress,BitVec.add_assoc,cancel] <;>
        rcases hr with rfl | rfl <;> decide +kernel
    · change (guardAt ((pc)-base) r && (guardAt ((pc + 2#64)-base) r && (guardAt ((pc + 6#64)-base) r && (guardAt ((pc + 6#64 + 4#64)-base) r && (guardAt ((pc + 6#64 + 8#64)-base) r && (guardAt ((pc + 6#64 + 10#64)-base) r && (guardAt ((pc + 6#64 + 12#64)-base) r && (guardAt ((pc + 6#64 + 14#64)-base) r && true)))))))) = true
      rcases site with rfl | rfl <;> simp only [routineAddress,BitVec.add_assoc,cancel] <;>
        rcases hr with rfl | rfl <;> decide +kernel
    · change (guardAt ((pc)-base) r && (guardAt ((pc + 2#64)-base) r && true)) = true
      rcases site with rfl | rfl <;> simp only [routineAddress,BitVec.add_assoc,cancel] <;>
        rcases hr with rfl | rfl <;> decide +kernel
  have loop (w : Bool) (x y : Addr) (steps : Nat) :
      Good base r (copyLoopEvents w (if w then pc else pc + 22#64) x y steps) := by
    rw [copyLoopEvents,append]
    refine ⟨?_,cycle w _ _ true⟩
    induction steps with
    | zero => rfl
    | succ k =>
      rw [takenCopyEvents,append]
      exact ⟨by assumption,cycle w _ _ false⟩
  unfold copyPayloadEvents
  rw [append]
  exact ⟨loop true _ _ _,loop false _ _ _⟩

theorem expandKeySafe (pc : s.pc = routineAddress base expand + 0x5e#64)
    (hr : r = 3#5 ∨ r = 4#5) : Good base r (runOpsEvents expandKeyCode s) := by
  simp only [expandKeyCode,runOpsEvents,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.width,
    Crypto.RISCV64.Op.accesses,Instruction.step,Good,List.all_cons,List.all_nil,check,
    pc_put,pc_write,pc_advance,pc,routineAddress,BitVec.add_assoc,cancel]
  rcases hr with rfl | rfl <;> decide +kernel

theorem infoSafe (pc : s.pc = routineAddress base expand + 0x66#64)
    (hr : r = 3#5 ∨ r = 4#5) : Good base r (runOpsEvents infoCode s) := by
  simp only [infoCode,runOpsEvents,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.width,
    Crypto.RISCV64.Op.accesses,Instruction.step,Good,List.all_cons,List.all_nil,check,
    pc_put,pc_write,pc_advance,pc,routineAddress,BitVec.add_assoc,cancel]
  rcases hr with rfl | rfl <;> decide +kernel

theorem seedHeaderSafe (pc : s.pc = routineAddress base expand + 0x9c#64)
    (hr : r = 3#5 ∨ r = 4#5) : Good base r (runOpsEvents seedHeaderCode s) := by
  simp only [seedHeaderCode,runOpsEvents,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.width,
    Crypto.RISCV64.Op.accesses,Instruction.step,Good,List.all_cons,List.all_nil,check,
    pc_put,pc_write,pc_advance,pc,routineAddress,BitVec.add_assoc,cancel]
  rcases hr with rfl | rfl <;> decide +kernel

theorem seedRegisterSafe (pc : s.pc = routineAddress base expand + 0xb0#64)
    (hr : r = 3#5 ∨ r = 4#5) : Good base r (runOpsEvents seedRegisterCode s) := by
  simp only [seedRegisterCode,runOpsEvents,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.width,
    Crypto.RISCV64.Op.accesses,Instruction.step,Good,List.all_cons,List.all_nil,check,
    pc_put,pc_write,pc_advance,pc,routineAddress,BitVec.add_assoc,cancel]
  rcases hr with rfl | rfl <;> decide +kernel

theorem loopSafe (pc : s.pc = routineAddress base expand + 0xd2#64)
    (hr : r = 3#5 ∨ r = 4#5) : Good base r (runOpsEvents loopCode s) := by
  simp only [loopCode,runOpsEvents,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.width,
    Crypto.RISCV64.Op.accesses,Instruction.step,Good,List.all_cons,List.all_nil,check,
    pc_put,pc_write,pc_advance,pc,routineAddress,BitVec.add_assoc,cancel]
  rcases hr with rfl | rfl <;> decide +kernel

theorem tagSafe (pc : s.pc = routineAddress base expand + 0xd6#64)
    (hr : r = 3#5 ∨ r = 4#5) : Good base r (runOpsEvents tagCode s) := by
  simp only [tagCode,runOpsEvents,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.width,
    Crypto.RISCV64.Op.accesses,Instruction.step,Good,List.all_cons,List.all_nil,check,
    pc_put,pc_write,pc_advance,pc,routineAddress,BitVec.add_assoc,cancel]
  rcases hr with rfl | rfl <;> decide +kernel

theorem firstHeaderSafe (pc : s.pc = routineAddress base expand + 0xe6#64)
    (hr : r = 3#5 ∨ r = 4#5) : Good base r (runOpsEvents firstHeaderCode s) := by
  simp only [firstHeaderCode,runOpsEvents,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.width,
    Crypto.RISCV64.Op.accesses,Instruction.step,Good,List.all_cons,List.all_nil,check,
    pc_put,pc_write,pc_advance,pc,routineAddress,BitVec.add_assoc,cancel]
  rcases hr with rfl | rfl <;> decide +kernel

theorem laterHeaderSafe (pc : s.pc = routineAddress base expand + 0xfc#64)
    (hr : r = 3#5 ∨ r = 4#5) : Good base r (runOpsEvents laterHeaderCode s) := by
  simp only [laterHeaderCode,runOpsEvents,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.width,
    Crypto.RISCV64.Op.accesses,Instruction.step,Good,List.all_cons,List.all_nil,check,
    pc_put,pc_write,pc_advance,pc,routineAddress,BitVec.add_assoc,cancel]
  rcases hr with rfl | rfl <;> decide +kernel

theorem previousSafe (pc : s.pc = routineAddress base expand + 0x10a#64)
    (hr : r = 3#5 ∨ r = 4#5) : Good base r (runOpsEvents previousCode s) := by
  simp only [previousCode,runOpsEvents,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.width,
    Crypto.RISCV64.Op.accesses,Instruction.step,Good,List.all_cons,List.all_nil,check,
    pc_put,pc_write,pc_advance,pc,routineAddress,BitVec.add_assoc,cancel]
  rcases hr with rfl | rfl <;> decide +kernel

theorem finishCallSafe (pc : s.pc = routineAddress base expand + 0x176#64)
    (hr : r = 3#5 ∨ r = 4#5) : Good base r (runOpsEvents finishCallCode s) := by
  simp only [finishCallCode,runOpsEvents,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.width,
    Crypto.RISCV64.Op.accesses,Instruction.step,Good,List.all_cons,List.all_nil,check,
    pc_put,pc_write,pc_advance,pc,routineAddress,BitVec.add_assoc,cancel]
  rcases hr with rfl | rfl <;> decide +kernel

theorem amountSafe (pc : s.pc = routineAddress base expand + 0x182#64)
    (hr : r = 3#5 ∨ r = 4#5) : Good base r (runOpsEvents amountCode s) := by
  simp only [amountCode,runOpsEvents,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.width,
    Crypto.RISCV64.Op.accesses,Instruction.step,Good,List.all_cons,List.all_nil,check,
    pc_put,pc_write,pc_advance,pc,routineAddress,BitVec.add_assoc,cancel]
  rcases hr with rfl | rfl <;> decide +kernel

theorem capAmountSafe (pc : s.pc = routineAddress base expand + 0x18e#64)
    (hr : r = 3#5 ∨ r = 4#5) : Good base r (runOpsEvents capAmountCode s) := by
  simp only [capAmountCode,runOpsEvents,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.width,
    Crypto.RISCV64.Op.accesses,Instruction.step,Good,List.all_cons,List.all_nil,check,
    pc_put,pc_write,pc_advance,pc,routineAddress,BitVec.add_assoc,cancel]
  rcases hr with rfl | rfl <;> decide +kernel

theorem outputAddressesSafe (pc : s.pc = routineAddress base expand + 0x190#64)
    (hr : r = 3#5 ∨ r = 4#5) : Good base r (runOpsEvents outputAddressesCode s) := by
  simp only [outputAddressesCode,runOpsEvents,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.width,
    Crypto.RISCV64.Op.accesses,Instruction.step,Good,List.all_cons,List.all_nil,check,
    pc_put,pc_write,pc_advance,pc,routineAddress,BitVec.add_assoc,cancel]
  rcases hr with rfl | rfl <;> decide +kernel

theorem stepSafe (pc : s.pc = routineAddress base expand + 0x1c2#64)
    (hr : r = 3#5 ∨ r = 4#5) : Good base r (runOpsEvents stepCode s) := by
  simp only [stepCode,runOpsEvents,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.width,
    Crypto.RISCV64.Op.accesses,Instruction.step,Good,List.all_cons,List.all_nil,check,
    pc_put,pc_write,pc_advance,pc,routineAddress,BitVec.add_assoc,cancel]
  rcases hr with rfl | rfl <;> decide +kernel

theorem successSafe (pc : s.pc = routineAddress base expand + 0x1ca#64)
    (hr : r = 3#5 ∨ r = 4#5) : Good base r (runOpsEvents successCode s) := by
  simp only [successCode,runOpsEvents,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.width,
    Crypto.RISCV64.Op.accesses,Instruction.step,Good,List.all_cons,List.all_nil,check,
    pc_put,pc_write,pc_advance,pc,routineAddress,BitVec.add_assoc,cancel]
  rcases hr with rfl | rfl <;> decide +kernel

end Quic.ExpandLabel.RISCV64.ABI
