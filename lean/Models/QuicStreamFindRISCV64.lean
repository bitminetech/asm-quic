import Expected.QuicStreamFindImages
import Models.RISCV64StableRAM

namespace Quic.StreamFind.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

inductive Encoding where
  | full (word : BitVec 32)
  | compressed (half : BitVec 16)

abbrev r : BitVec 5 → regidx := .Regidx
abbrev cr : BitVec 3 → cregidx := .Cregidx

def mulLow : mul_op := ⟨.Low, .Signed, .Signed⟩

def instructions : List (Nat × Encoding × instruction) :=
  [(0, .full 0x3a053283, .LOAD (928, r 10, r 5, false, 8)),
   (4, .full 0x0005b303, .LOAD (0, r 11, r 6, false, 8)),
   (8, .compressed 0x6210, .C_LD (0, cr 4, cr 4)),
   (10, .full 0x16000393, .ITYPE (352, r 0, r 7, .ADDI)),
   (14, .compressed 0x5e7d, .C_LI (-1, r 28)),
   (16, .full 0x01c30e63, .BTYPE (28, r 28, r 6, .BEQ)),
   (20, .full 0x02730333, .MUL (r 7, r 6, r 6, mulLow)),
   (24, .compressed 0x9316, .C_ADD (r 6, r 5)),
   (26, .full 0x00650eb3, .RTYPE (r 6, r 10, r 29, .ADD)),
   (30, .full 0x020ebf03, .LOAD (32, r 29, r 30, false, 8)),
   (34, .full 0x00cf0563, .BTYPE (10, r 12, r 30, .BEQ)),
   (38, .full 0x018eb303, .LOAD (24, r 29, r 6, false, 8)),
   (42, .compressed 0xb7dd, .C_J (-13)),
   (44, .full 0x0066b023, .STORE (0, r 6, r 13, 8)),
   (48, .compressed 0x4501, .C_LI (0, r 10)),
   (50, .compressed 0x8082, .C_JR (r 1))]

def encodingBytes : Encoding → List UInt8
  | .full word => (List.range 4).map fun i => UInt8.ofBitVec ((word >>> (8 * i)).setWidth 8)
  | .compressed half => (List.range 2).map fun i => UInt8.ofBitVec ((half >>> (8 * i)).setWidth 8)

noncomputable def decode : Encoding → SailM instruction
  | .full word => encdec_backwards word
  | .compressed half => encdec_compressed_backwards half

noncomputable def executeSite : instruction → SailM ExecutionResult
  | .LOAD (offset, src, dst, false, 8) => execute_LOAD offset src dst false 8
  | .C_LD (0, .Cregidx 4, .Cregidx 4) => execute_LOAD 0 (r 12) (r 12) false 8
  | .ITYPE (imm, src, dst, .ADDI) => execute_ITYPE imm src dst .ADDI
  | .C_LI (imm, dst) => execute_ITYPE (imm.signExtend 12) (r 0) dst .ADDI
  | .BTYPE (imm, src, first, .BEQ) => execute_BTYPE imm src first .BEQ
  | .MUL (src, first, dst, operation) => execute_MUL src first dst operation
  | .C_ADD (dst, src) => execute_RTYPE src dst dst .ADD
  | .RTYPE (src, first, dst, .ADD) => execute_RTYPE src first dst .ADD
  | .C_J imm => execute_JAL (sign_extend (imm +++ 0#1)) (r 0)
  | .STORE (offset, src, dst, 8) => execute_STORE offset src dst 8
  | .C_JR src => execute_JALR 0 src (r 0)
  | _ => pure (.Illegal_Instruction ())

end Quic.StreamFind.RISCV64
