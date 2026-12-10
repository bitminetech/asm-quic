import Requirements.QuicHpMask
import Models.RISCV64LinuxRAM

noncomputable section
namespace Quic.HpMask.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

inductive Encoding where
  | compressed (w : BitVec 16)
  | base (w : BitVec 32)

def Encoding.width : Encoding → Nat
  | .compressed _ => 2
  | .base _ => 4

def Encoding.fetchResult : Encoding → FetchResult
  | .compressed w => .F_RVC w
  | .base w => .F_Base w

def Encoding.decode : Encoding → SailM instruction
  | .compressed w => encdec_compressed_backwards w
  | .base w => encdec_backwards w

def Encoding.bytes : Encoding → List UInt8
  | .compressed w => [UInt8.ofBitVec (w.extractLsb' 0 8), UInt8.ofBitVec (w.extractLsb' 8 8)]
  | .base w => (List.range 4).map fun i => UInt8.ofBitVec (w.extractLsb' (8 * i) 8)

structure Site where
  offset : Nat
  encoding : Encoding
  instr : instruction

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev cr : BitVec 3 → cregidx := .Cregidx

def sites : List Site :=
[
  ⟨0, .compressed 0x7155, .C_ADDI16SP (-13)⟩,
  ⟨2, .compressed 0xe006, .C_SDSP (0, r 1)⟩,
  ⟨4, .compressed 0xe422, .C_SDSP (1, r 8)⟩,
  ⟨6, .compressed 0xe826, .C_SDSP (2, r 9)⟩,
  ⟨8, .compressed 0xec4a, .C_SDSP (3, r 18)⟩,
  ⟨10, .compressed 0xf04e, .C_SDSP (4, r 19)⟩,
  ⟨12, .compressed 0xf452, .C_SDSP (5, r 20)⟩,
  ⟨14, .compressed 0xf856, .C_SDSP (6, r 21)⟩,
  ⟨16, .compressed 0xfc5a, .C_SDSP (7, r 22)⟩,
  ⟨18, .compressed 0xe0de, .C_SDSP (8, r 23)⟩,
  ⟨20, .compressed 0xe4e2, .C_SDSP (9, r 24)⟩,
  ⟨22, .compressed 0xe8e6, .C_SDSP (10, r 25)⟩,
  ⟨24, .compressed 0xecea, .C_SDSP (11, r 26)⟩,
  ⟨26, .compressed 0xf0ee, .C_SDSP (12, r 27)⟩,
  ⟨28, .compressed 0x8932, .C_MV (r 18, r 12)⟩,
  ⟨30, .base 0x0005b283, .LOAD (0, r 11, r 5, false, 8)⟩,
  ⟨34, .base 0x0085b303, .LOAD (8, r 11, r 6, false, 8)⟩,
  ⟨38, .compressed 0xe196, .C_SDSP (24, r 5)⟩,
  ⟨40, .compressed 0xe59a, .C_SDSP (25, r 6)⟩,
  ⟨42, .compressed 0x42c1, .C_LI (16, r 5)⟩,
  ⟨44, .compressed 0xe116, .C_SDSP (16, r 5)⟩,
  ⟨46, .base 0x02800f93, .ITYPE (40, r 0, r 31, .ADDI)⟩,
  ⟨50, .compressed 0xf8fe, .C_SDSP (14, r 31)⟩,
  ⟨52, .compressed 0x4fe1, .C_LI (24, r 31)⟩,
  ⟨54, .compressed 0xfcfe, .C_SDSP (15, r 31)⟩,
  ⟨56, .compressed 0xe502, .C_SDSP (17, r 0)⟩,
  ⟨58, .compressed 0xe902, .C_SDSP (18, r 0)⟩,
  ⟨60, .base 0x02800293, .ITYPE (40, r 0, r 5, .ADDI)⟩,
  ⟨64, .compressed 0xed16, .C_SDSP (19, r 5)⟩,
  ⟨66, .compressed 0x018c, .C_ADDI4SPN (cr 3, 48)⟩,
  ⟨68, .compressed 0x1890, .C_ADDI4SPN (cr 4, 28)⟩,
  ⟨70, .compressed 0x0934, .C_ADDI4SPN (cr 5, 38)⟩,
  ⟨72, .base 0x5180b0ef, .JAL (46360, r 1)⟩,
  ⟨76, .compressed 0xe519, .C_BNEZ (7, cr 2)⟩,
  ⟨78, .compressed 0x72ca, .C_LDSP (22, r 5)⟩,
  ⟨80, .compressed 0x736a, .C_LDSP (23, r 6)⟩,
  ⟨82, .base 0x00593023, .STORE (0, r 5, r 18, 8)⟩,
  ⟨86, .base 0x00693423, .STORE (8, r 6, r 18, 8)⟩,
  ⟨90, .compressed 0x6082, .C_LDSP (0, r 1)⟩,
  ⟨92, .compressed 0x6422, .C_LDSP (1, r 8)⟩,
  ⟨94, .compressed 0x64c2, .C_LDSP (2, r 9)⟩,
  ⟨96, .compressed 0x6962, .C_LDSP (3, r 18)⟩,
  ⟨98, .compressed 0x7982, .C_LDSP (4, r 19)⟩,
  ⟨100, .compressed 0x7a22, .C_LDSP (5, r 20)⟩,
  ⟨102, .compressed 0x7ac2, .C_LDSP (6, r 21)⟩,
  ⟨104, .compressed 0x7b62, .C_LDSP (7, r 22)⟩,
  ⟨106, .compressed 0x6b86, .C_LDSP (8, r 23)⟩,
  ⟨108, .compressed 0x6c26, .C_LDSP (9, r 24)⟩,
  ⟨110, .compressed 0x6cc6, .C_LDSP (10, r 25)⟩,
  ⟨112, .compressed 0x6d66, .C_LDSP (11, r 26)⟩,
  ⟨114, .compressed 0x7d86, .C_LDSP (12, r 27)⟩,
  ⟨116, .compressed 0x6169, .C_ADDI16SP 13⟩,
  ⟨118, .compressed 0x8082, .C_JR (r 1)⟩
]

def image : List UInt8 := sites.flatMap (·.encoding.bytes)

def executeScalar (instr : instruction) : SailM ExecutionResult :=
  match instr with
  | .ITYPE (imm, src, dst, op) => execute_ITYPE imm src dst op
  | .RTYPE (src2, src1, dst, op) => execute_RTYPE src2 src1 dst op
  | .LOAD (imm, src, dst, unsigned, width) => execute_LOAD imm src dst unsigned width
  | .STORE (imm, src, dst, width) => execute_STORE imm src dst width
  | .JAL (imm, dst) => execute_JAL imm dst
  | .JALR (imm, src, dst) => execute_JALR imm src dst
  | .BTYPE (imm, src2, src1, op) => execute_BTYPE imm src2 src1 op
  | _ => pure (.Illegal_Instruction ())

def expand (instr : instruction) : ExecutionResult :=
  match instr with
  | .C_ADDI16SP imm => execute_C_ADDI16SP imm
  | .C_ADDI4SPN (dst, imm) => execute_C_ADDI4SPN dst imm
  | .C_SDSP (offset, src) => execute_C_SDSP offset src
  | .C_LDSP (offset, dst) => execute_C_LDSP offset dst
  | .C_LI (imm, dst) => execute_C_LI imm dst
  | .C_MV (dst, src) => execute_C_MV dst src
  | .C_BNEZ (imm, src) => execute_C_BNEZ imm src
  | .C_JR src => execute_C_JR src
  | _ => .ExecuteAs instr

def execute (instr : instruction) : SailM ExecutionResult :=
  match expand instr with
  | .ExecuteAs scalar => executeScalar scalar
  | other => pure other

inductive Replay (base : Address) : RAMMachine → Nat → RAMMachine → Prop where
  | done (s) : Replay base s 0 s
  | step {s t u : RAMMachine} {n : Nat} {site : Site} (member : site ∈ sites)
      (pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (fetched : (fetch ()).run s = .ok site.encoding.fetchResult s)
      (decoded : site.encoding.decode.run s = .ok site.instr s)
      (retired : (retireDecoded execute site.encoding.width site.instr).run s = .ok true t)
      (tail : Replay base t n u) : Replay base s (n+1) u

end Quic.HpMask.RISCV64

namespace Quic.HpMask.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

/-- Profile-relative decode guarantee for every instruction through the RV64 return. -/
def DecodeExpected : Prop :=
  ∀ (m : RAMMachine),
    (currentlyEnabled .Ext_Zca).run m = .ok true m →
    (currentlyEnabled .Ext_Zicfilp).run m = .ok false m →
    ∀ site ∈ sites, site.encoding.decode.run m = .ok site.instr m

end Quic.HpMask.RISCV64
