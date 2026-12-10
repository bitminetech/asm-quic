import Models.QuicMaskHeaderRISCV64
import Proofs.RISCV64LinuxRAM

noncomputable section
namespace Quic.MaskHeader.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

private theorem runDecodeRegister (word : BitVec 5) (m : RAMMachine) :
    (encdec_reg_backwards word).run m =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) m := rfl

private theorem pauseEnabled (m : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
  simp only [currentlyEnabled, hartSupports, run_pure]

set_option maxRecDepth 1000000
set_option maxHeartbeats 60000000
set_option linter.unusedSimpArgs false

theorem decodeSite0 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00053283).run m = .ok (.LOAD (0, r 10, r 5, false, 8)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

theorem decodeSite4 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x0005b303).run m = .ok (.LOAD (0, r 11, r 6, false, 8)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

theorem decodeSite8 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x030e).run m = .ok (.C_SLLI (3, r 6)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

theorem decodeSite10 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x4385).run m = .ok (.C_LI (1, r 7)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

theorem decodeSite12 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x006393b3).run m = .ok (.RTYPE (r 6, r 7, r 7, .SLL)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

theorem decodeSite16 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x13fd).run m = .ok (.C_ADDI (-1, r 7)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

theorem decodeSite18 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x03a2).run m = .ok (.C_SLLI (8, r 7)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

theorem decodeSite20 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x0032de13).run m = .ok (.SHIFTIOP (3, r 5, r 28, .SRLI)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

theorem decodeSite24 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x010e7e13).run m = .ok (.ITYPE (16, r 28, r 28, .ANDI)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

theorem decodeSite28 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x01fe4e13).run m = .ok (.ITYPE (31, r 28, r 28, .XORI)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

theorem decodeSite32 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x01c3e3b3).run m = .ok (.RTYPE (r 28, r 7, r 7, .OR)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

theorem decodeSite36 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00063303).run m = .ok (.LOAD (0, r 12, r 6, false, 8)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

theorem decodeSite40 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x0063f3b3).run m = .ok (.RTYPE (r 6, r 7, r 7, .AND)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

theorem decodeSite44 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x0072c2b3).run m = .ok (.RTYPE (r 7, r 5, r 5, .XOR)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

theorem decodeSite48 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00553023).run m = .ok (.STORE (0, r 5, r 10, 8)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

theorem decodeSite52 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x4501).run m = .ok (.C_LI (0, r 10)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

theorem decodeSite54 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x8082).run m = .ok (.C_JR (r 1)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

def decodeEncoding : Encoding → SailM instruction
  | .short word => encdec_compressed_backwards word
  | .long word => encdec_backwards word

theorem decoded_image (m : RAMMachine)
    (short : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (long : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    decodedSites.map (fun (_, code, _) => (decodeEncoding code).run m) =
      decodedSites.map (fun (_, _, ast) => .ok ast m) := by
  simp only [decodedSites, List.map_cons, List.map_nil, decodeEncoding,
    decodeSite0 m long,
    decodeSite4 m long,
    decodeSite8 m short,
    decodeSite10 m short,
    decodeSite12 m long,
    decodeSite16 m short,
    decodeSite18 m short,
    decodeSite20 m long,
    decodeSite24 m long,
    decodeSite28 m long,
    decodeSite32 m long,
    decodeSite36 m long,
    decodeSite40 m long,
    decodeSite44 m long,
    decodeSite48 m long,
    decodeSite52 m short,
    decodeSite54 m short]

theorem decodedAt (m : RAMMachine) (offset : Nat) (code : Encoding) (ast : instruction)
    (known : (offset, code, ast) ∈ decodedSites)
    (short : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (long : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (decodeEncoding code).run m = .ok ast m := by
  obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp known
  have atIndex := congrArg (fun xs => xs[i]?) (decoded_image m short long)
  have site : decodedSites[i]? = some (offset, code, ast) := by simp [hi, eq]
  simpa only [List.getElem?_map, site, Option.map_some, Option.some.injEq] using atIndex

theorem exactImage : decodedSites.flatMap (fun (_, code, _) => code.bytes) = bytes := by
  decide +kernel

theorem offsetsCoverImage :
    (decodedSites.map (fun (_, code, _) => code.bytes.length)).scanl Nat.add 0 =
      decodedSites.map (fun (offset, _, _) => offset) ++ [bytes.length] := by
  decide +kernel

private def compressedExpansion : instruction → Option ExecutionResult
  | .C_ADDI (imm, dst) => some (execute_C_ADDI imm dst)
  | .C_LI (imm, dst) => some (execute_C_LI imm dst)
  | .C_SLLI (imm, dst) => some (execute_C_SLLI imm dst)
  | .C_JR src => some (execute_C_JR src)
  | _ => none

private def dispatchExpansion : ExecutionResult → SailM ExecutionResult
  | .ExecuteAs (.LOAD (imm, src, dst, zero, width)) => execute_LOAD imm src dst zero width
  | .ExecuteAs (.ITYPE (imm, src, dst, op)) => execute_ITYPE imm src dst op
  | .ExecuteAs (.RTYPE (rs2, rs1, dst, op)) => execute_RTYPE rs2 rs1 dst op
  | .ExecuteAs (.SHIFTIOP (imm, src, dst, op)) => execute_SHIFTIOP imm src dst op
  | .ExecuteAs (.JALR (imm, src, dst)) => execute_JALR imm src dst
  | other => pure other

/-- Verify the leaf's dispatch for each reached compressed instruction
against that instruction's pinned Sail ExecuteAs handler. -/
theorem compressedHandlers :
    decodedSites.map (fun (_, _, op) => (compressedExpansion op).map dispatchExpansion) =
      decodedSites.map (fun (_, code, op) => match code with
        | .short _ => some (executeSite op)
        | .long _ => none) := by
  rfl

end Quic.MaskHeader.RISCV64
