import Models.RISCV64WordRAM

noncomputable section
namespace Quic.Nonce.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c (v : BitVec 3) : regidx := r (v.zeroExtend 5 + 8)

def bytes : List UInt8 :=
  [0x14,0x69, 0x03,0x67,0x85,0x01, 0x83,0xb2,0x05,0x00, 0x14,0xe2, 0x18,0xc6,
   0x23,0x26,0x06,0x00, 0x81,0x46, 0x13,0x07,0x80,0x03, 0x93,0x07,0x46,0x00,
   0xb6,0x97, 0x03,0xc8,0x07,0x00, 0xb3,0xd8,0xe2,0x00, 0x33,0x48,0x18,0x01,
   0x23,0x80,0x07,0x01, 0x85,0x06, 0x61,0x17, 0xe3,0x53,0x07,0xfe, 0x01,0x45, 0x82,0x80]

def offsets : List Nat := [0,2,6,10,12,14,18,20,24,28,30,34,38,42,46,48,50,54,56]

/-- Standard compressed encodings are expanded into the pinned base handlers. -/
def executeSite : instruction → SailM ExecutionResult
  | .ITYPE (imm, src, dst, .ADDI) => execute_ITYPE imm src dst .ADDI
  | .LOAD (imm, src, dst, u, width) => execute_LOAD imm src dst u width
  | .STORE (imm, src, dst, width) => execute_STORE imm src dst width
  | .RTYPE (src₂, src₁, dst, .ADD) => execute_RTYPE src₂ src₁ dst .ADD
  | .RTYPE (src₂, src₁, dst, .SRL) => execute_RTYPE src₂ src₁ dst .SRL
  | .RTYPE (src₂, src₁, dst, .XOR) => execute_RTYPE src₂ src₁ dst .XOR
  | .BTYPE (imm, src₂, src₁, .BGE) => execute_BTYPE imm src₂ src₁ .BGE
  | .C_LD (imm, .Cregidx src, .Cregidx dst) =>
      execute_LOAD ((imm.zeroExtend 12) <<< 3) (c src) (c dst) false 8
  | .C_SD (imm, .Cregidx dst, .Cregidx src) =>
      execute_STORE ((imm.zeroExtend 12) <<< 3) (c src) (c dst) 8
  | .C_SW (imm, .Cregidx dst, .Cregidx src) =>
      execute_STORE ((imm.zeroExtend 12) <<< 2) (c src) (c dst) 4
  | .C_ADD (dst, src) => execute_RTYPE src dst dst .ADD
  | .C_ADDI (imm, dst) => execute_ITYPE (imm.signExtend 12) dst dst .ADDI
  | .C_LI (imm, dst) => execute_ITYPE (imm.signExtend 12) (r 0) dst .ADDI
  | .C_JR src => execute_JALR 0 src (r 0)
  | _ => pure (.Illegal_Instruction ())

def retireSteps : Nat → SailM Bool
  | 0 => pure true
  | n + 1 => do
      let ok ← retireFetched executeSite
      if ok then retireSteps n else pure false

def halfword (offset : Nat) : BitVec 16 := bytes[offset + 1]!.toBitVec ++ bytes[offset]!.toBitVec

def highHalf (mapping : LinuxMapping) (base : Address) (offset : Nat) : BitVec 16 :=
  if offset + 4 ≤ bytes.length then halfword (offset + 2)
  else mappedBytes mapping (base + BitVec.ofNat 64 (offset + 2)) 2

end Quic.Nonce.RISCV64
