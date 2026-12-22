import Models.AsmCrypto.Basic
import Proofs.AsmCrypto.HMACSHA256.RISCV64DecodeCertificate
import Proofs.AsmCrypto.RISCV64.SailScheduling
import Proofs.AsmCrypto.HMACSHA256.RISCV64Program

namespace Crypto.HMACSHA256.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open LeanRV64D LeanRV64D.Functions
theorem hmac_projection_shared (bytes : Nat) (ast : instruction) (op : Op) (reference : Instruction)
    (projected : hmacInstruction (bytes, ast) = some op)
    (noZeroJump : ∀ d imm, op = .jal d imm → d ≠ 0)
    (shared : shaInstruction (bytes, ast) = some reference) :
    op = .scalar reference := by
  unfold hmacInstruction at projected
  simp only at projected
  split at projected
  next y x d => simp [shaInstruction, scalarOp, scalar, expanded] at shared
  next imm d => simp [shaInstruction, scalarOp, scalar, expanded] at shared
  next imm d =>
    injection projected with same
    subst op
    cases d with | Regidx r =>
    have nonzero : r ≠ 0#5 := noZeroJump (index (.Regidx r)) _ rfl
    simp [shaInstruction, scalarOp, scalar, expanded] at shared
    split at shared <;> simp_all
  next operands =>
    obtain ⟨d, r⟩ := operands
    simp [shaInstruction, scalarOp, scalar, expanded, execute_C_SUB] at shared
  next operands =>
    obtain ⟨imm, d⟩ := operands
    simp [shaInstruction, scalarOp, scalar, expanded, execute_C_LUI] at shared
  next =>
    rw [shared] at projected
    change some (.scalar reference) = some op at projected
    exact (Option.some.inj projected).symm

/-- Extract the loaded byte witness from the existing linked fetch, which
checks every byte in the legacy instruction's decoded width. -/
theorem linked_fetch_bytes (r : Routine) (base : Addr) (s : CPU) (op : Op)
    (fetched : r.fetch (decodeAt r) Op.width (routineAddress base r) s.pc s.mem.read8 = some op) :
    let off := (s.pc - routineAddress base r).toNat
    decodeAt r off = some op ∧ off + op.width ≤ r.image.size ∧
      ∀ j < op.width, s.mem.read8 (s.pc + BitVec.ofNat 64 j) = r.image[off + j]!.toBitVec := by
  let off := (s.pc - routineAddress base r).toNat
  change decodeAt r off = some op ∧ _
  by_cases inside : off < r.image.size
  · cases instruction : decodeAt r off with
    | none =>
      simp [Routine.fetch, show (s.pc - routineAddress base r).toNat = off from rfl,
        inside, instruction, guard, failure] at fetched
    | some inst =>
      by_cases fits : 0 < inst.width ∧ off + inst.width ≤ r.image.size
      · let loaded := ∀ j < inst.width, s.mem.read8 (s.pc + BitVec.ofNat 64 j) =
            r.image[off + j]!.toBitVec
        have sourceFetch : ((if loaded then some () else none).bind fun _ => some inst) =
            some op := by
          simpa [Routine.fetch, show (s.pc - routineAddress base r).toNat = off from rfl,
            inside, instruction, fits, guard, loaded] using fetched
        by_cases source : loaded
        · rw [if_pos source] at sourceFetch
          have same : inst = op := Option.some.inj sourceFetch
          subst inst
          exact ⟨rfl, fits.2, source⟩
        · simp [source] at sourceFetch
      · simp [Routine.fetch, show (s.pc - routineAddress base r).toNat = off from rfl,
          inside, instruction, fits, guard, failure] at fetched
  · simp [Routine.fetch, show (s.pc - routineAddress base r).toNat = off from rfl,
      inside, guard, failure] at fetched


theorem hmac_decode_from_linked_memory (r : Routine) (base : Addr) (m : Machine) (s : CPU)
    (op : Op) (ast : instruction) (bytes : Nat)
    (fetched : r.fetch (decodeAt r) Op.width (routineAddress base r) s.pc s.mem.read8 = some op)
    (width : op.width = bytes) (widthMin : 2 ≤ bytes)
    (certificate : decodeResult m (fun idx => r.image[idx]!.toBitVec)
        (s.pc - routineAddress base r).toNat r.image.size = some (bytes, .ok ast m)) :
    decodeFetched m (instructionBits s.mem s.pc) = some (bytes, .ok ast m) := by
  let off := (s.pc - routineAddress base r).toNat
  obtain ⟨_, _, loaded⟩ := linked_fetch_bytes r base s op fetched
  rw [width] at loaded
  have lo (j : Nat) (bound : j < bytes) :
      s.mem.read8 (s.pc + BitVec.ofNat 64 j) = r.image[off + j]!.toBitVec :=
    loaded j bound
  apply decodeFetched_of_image_prefix _ _ certificate
  · simpa only [Arm64.Memory.read16, Nat.add_zero] using
      congrArg₂ BitVec.append (lo 1 (by omega)) (lo 0 (by omega))
  · intro four
    simpa only [Arm64.Memory.read32, littleWord, Nat.add_zero] using
      congrArg₂ BitVec.append
        (congrArg₂ BitVec.append (congrArg₂ BitVec.append (lo 3 (by omega)) (lo 2 (by omega)))
          (lo 1 (by omega)))
        (lo 0 (by omega))
end Crypto.HMACSHA256.RISCV64
