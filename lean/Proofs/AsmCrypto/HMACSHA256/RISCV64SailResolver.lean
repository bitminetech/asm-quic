import Proofs.AsmCrypto.HMACSHA256.RISCV64SailProjection
import Proofs.AsmCrypto.HMACSHA256.RISCV64SailAcceptedOffsets

namespace Crypto.HMACSHA256.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort Crypto.Baseline
open LeanRV64D LeanRV64D.Functions
/-- Image facts used by a linked instruction. They concern instruction
boundaries and encoded operands, and contain no execution or data outcomes. -/
structure LocalDecodeCertificate (base : Addr) (config : Machine)
    (r : Routine) (s : CPU) (op : Op) : Prop where
  decode : ∀ m, DecodeProfile m → ∃ bytes ast,
    op.width = bytes ∧ 2 ≤ bytes ∧
    decodeResult m (fun idx => r.image[idx]!.toBitVec)
      (s.pc - routineAddress base r).toNat r.image.size = some (bytes, .ok ast m) ∧
    hmacInstruction (bytes, ast) = some op ∧
    (∀ reference, shaInstruction (bytes, ast) = some reference →
      op = .scalar reference ∧ validOperands reference.op = true)
  jumpImmediate : ∀ d displacement, op = .jal d displacement → displacement.toNat % 2 = 0

/-- All admitted offsets of an HMAC body have checked Sail decode and
operand evidence, including offsets in the middle of a legacy word. -/
theorem LocalDecodeCertificate.hmac_body {base : Addr} {config : Machine} {r : Routine}
    {s : CPU} {op : Op} (body : HMACBody r) (board : DecodeProfile config)
    (fetched : r.fetch (decodeAt r) Op.width (routineAddress base r) s.pc s.mem.read8 = some op) :
    LocalDecodeCertificate base config r s op := by
  obtain ⟨legacy, _, _⟩ := linked_fetch_bytes r base s op fetched
  have inside : (s.pc - routineAddress base r).toNat < r.image.size := by
    apply Classical.byContradiction; intro outside
    unfold Routine.fetch at fetched
    simp only [guard, if_neg outside, failure, Bind.bind, Option.bind] at fetched
    contradiction
  refine ⟨?_, ?_⟩
  · intro m same
    obtain ⟨bytes, ast, width, minimum, decode, projected, arithmetic, jump⟩ :=
      certified_hmac_decode body inside legacy m same
    refine ⟨bytes, ast, width, minimum, decode, projected, ?_⟩
    intro reference shared
    have sameOp := hmac_projection_shared bytes ast op reference projected
      (fun d imm eq => (jump d imm eq).1) shared
    exact ⟨sameOp, arithmetic reference sameOp⟩
  · intro dst disp shape
    obtain ⟨_, _, _, _, _, _, _, jump⟩ :=
      certified_hmac_decode body inside legacy config board
    exact (jump dst disp shape).2
end Crypto.HMACSHA256.RISCV64
