import Models.RISCV64StableRAM
import Models.RISCV64WordRAM
import Expected.QuicStreamLostImages

noncomputable section
namespace Quic.StreamLoss.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

inductive Encoding where
  | compressed (word : BitVec 16)
  | standard (word : BitVec 32)

def Encoding.bytes : Encoding → List (BitVec 8)
  | .compressed w => [w.truncate 8, (w >>> 8).truncate 8]
  | .standard w => [w.truncate 8, (w >>> 8).truncate 8, (w >>> 16).truncate 8, (w >>> 24).truncate 8]

structure Site where
  offset : Nat
  encoding : Encoding
  decoded : instruction

/-- Linked Linux RV64 image, preserving the actual compressed instruction encodings. -/
def sites : List Site :=
  [⟨0, .compressed 0x7175, .C_ADDI16SP (-9)⟩,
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
   ⟨28, .compressed 0x892a, .C_MV (r 18, r 10)⟩,
   ⟨30, .standard 0x0005b983, .LOAD (0, r 11, r 19, false, 8)⟩,
   ⟨34, .standard 0x0085ba03, .LOAD (8, r 11, r 20, false, 8)⟩,
   ⟨38, .compressed 0x6994, .C_LD (2, c 3, c 5)⟩,
   ⟨40, .compressed 0x4501, .C_LI (0, r 10)⟩,
   ⟨42, .standard 0x03093283, .LOAD (48, r 18, r 5, false, 8)⟩,
   ⟨46, .standard 0x03429313, .SHIFTIOP (52, r 5, r 6, .SLLI)⟩,
   ⟨50, .standard 0x02034b63, .BTYPE (54, r 0, r 6, .BLT)⟩,
   ⟨54, .compressed 0xca89, .C_BEQZ (9, c 5)⟩,
   ⟨56, .standard 0x0c893303, .LOAD (200, r 18, r 6, false, 8)⟩,
   ⟨60, .standard 0x00034663, .BTYPE (12, r 0, r 6, .BLT)⟩,
   ⟨64, .standard 0x0802e293, .ITYPE (128, r 5, r 5, .ORI)⟩,
   ⟨68, .standard 0x02593823, .STORE (48, r 5, r 18, 8)⟩,
   ⟨72, .standard 0x07093283, .LOAD (112, r 18, r 5, false, 8)⟩,
   ⟨76, .standard 0x0059f363, .BTYPE (6, r 5, r 19, .BGEU)⟩,
   ⟨80, .compressed 0x8996, .C_MV (r 19, r 5)⟩,
   ⟨82, .standard 0x0149fb63, .BTYPE (22, r 20, r 19, .BGEU)⟩,
   ⟨86, .standard 0x08090513, .ITYPE (128, r 18, r 10, .ADDI)⟩,
   ⟨90, .compressed 0xf8ce, .C_SDSP (14, r 19)⟩,
   ⟨92, .compressed 0xfcd2, .C_SDSP (15, r 20)⟩,
   ⟨94, .compressed 0x4291, .C_LI (4, r 5)⟩,
   ⟨96, .compressed 0xe116, .C_SDSP (16, r 5)⟩,
   ⟨98, .compressed 0x188c, .C_ADDI4SPN (c 3, 28)⟩,
   ⟨100, .standard 0x03c000ef, .JAL (60, r 1)⟩,
   ⟨104, .compressed 0x6082, .C_LDSP (0, r 1)⟩,
   ⟨106, .compressed 0x6422, .C_LDSP (1, r 8)⟩,
   ⟨108, .compressed 0x64c2, .C_LDSP (2, r 9)⟩,
   ⟨110, .compressed 0x6962, .C_LDSP (3, r 18)⟩,
   ⟨112, .compressed 0x7982, .C_LDSP (4, r 19)⟩,
   ⟨114, .compressed 0x7a22, .C_LDSP (5, r 20)⟩,
   ⟨116, .compressed 0x7ac2, .C_LDSP (6, r 21)⟩,
   ⟨118, .compressed 0x7b62, .C_LDSP (7, r 22)⟩,
   ⟨120, .compressed 0x6b86, .C_LDSP (8, r 23)⟩,
   ⟨122, .compressed 0x6c26, .C_LDSP (9, r 24)⟩,
   ⟨124, .compressed 0x6cc6, .C_LDSP (10, r 25)⟩,
   ⟨126, .compressed 0x6d66, .C_LDSP (11, r 26)⟩,
   ⟨128, .compressed 0x7d86, .C_LDSP (12, r 27)⟩,
   ⟨130, .compressed 0x6149, .C_ADDI16SP (9)⟩,
   ⟨132, .compressed 0x8082, .C_JR (r 1)⟩]

def bytes : List (BitVec 8) := sites.flatMap (fun site => site.encoding.bytes)

def halfword (offset : Nat) : BitVec 16 :=
  if offset = 134 then 0x13 else bytes[offset+1]! ++ bytes[offset]!

def decode (offset : Nat) : SailM instruction :=
  if isRVC (halfword offset) then encdec_compressed_backwards (halfword offset)
  else encdec_backwards (halfword (offset+2) ++ halfword offset)

def fetchDecode : SailM (Option instruction) := do
  match ← fetch () with
  | .F_RVC word => return some (← encdec_compressed_backwards word)
  | .F_Base word => return some (← encdec_backwards word)
  | _ => return none

def PartitionExpected : Prop :=
  bytes.length = 134 ∧
  ((sites.map fun site => site.encoding.bytes.length).scanl Nat.add 0) =
    sites.map Site.offset ++ [134]

def DecodeExpected : Prop :=
  ∀ (m : RAMMachine) (site : Site), site ∈ sites →
    (currentlyEnabled .Ext_Zca).run m = .ok true m →
    (currentlyEnabled .Ext_Zicfilp).run m = .ok false m →
    (decode site.offset).run m = .ok site.decoded m

def FetchExpected : Prop :=
  ∀ (mapping : LinuxMapping) (m : RAMMachine) (pc : Address) (site : Site),
    site ∈ sites → m.regs.get? .PC = some pc →
    Sail.BitVec.access pc 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run m = .ok true m →
    (currentlyEnabled .Ext_Zicfilp).run m = .ok false m →
    InitialFetchGranules mapping m pc (halfword site.offset) (halfword (site.offset+2)) →
    fetchDecode.run m = .ok (some site.decoded) m

def expand (i : instruction) : instruction :=
  let result := match i with
    | .C_ADDI16SP v => execute_C_ADDI16SP v
    | .C_ADDI4SPN (dst, off) => execute_C_ADDI4SPN dst off
    | .C_SDSP (off, src) => execute_C_SDSP off src
    | .C_LDSP (off, dst) => execute_C_LDSP off dst
    | .C_LD (imm, src, dst) => execute_C_LD imm src dst
    | .C_SD (imm, src, dst) => execute_C_SD imm src dst
    | .C_LI (imm, dst) => execute_C_LI imm dst
    | .C_LUI (imm, dst) => execute_C_LUI imm dst
    | .C_MV (rhs, dst) => execute_C_MV rhs dst
    | .C_ADDI (imm, dst) => execute_C_ADDI imm dst
    | .C_ADD (rhs, dst) => execute_C_ADD rhs dst
    | .C_SLLI (imm, dst) => execute_C_SLLI imm dst
    | .C_SRLI (imm, dst) => execute_C_SRLI imm dst
    | .C_ANDI (imm, dst) => execute_C_ANDI imm dst
    | .C_J off => execute_C_J off
    | .C_JR src => execute_C_JR src
    | .C_BEQZ (off, src) => execute_C_BEQZ off src
    | .C_BNEZ (off, src) => execute_C_BNEZ off src
    | _ => .ExecuteAs i
  match result with
  | .ExecuteAs expanded => expanded
  | _ => i

def scalar : instruction → SailM ExecutionResult
  | .LOAD (imm, src, dst, u, w) => execute_LOAD imm src dst u w
  | .STORE (imm, dst, src, w) => execute_STORE imm dst src w
  | .SHIFTIOP (imm, src, dst, op) => execute_SHIFTIOP imm src dst op
  | .RTYPE (rhs, lhs, dst, op) => execute_RTYPE rhs lhs dst op
  | .UTYPE (imm, dst, op) => execute_UTYPE imm dst op
  | .DIV (rhs, lhs, dst, u) => execute_DIV rhs lhs dst u
  | .MUL (rhs, lhs, dst, op) => execute_MUL rhs lhs dst op
  | .BTYPE (imm, rhs, lhs, op) => execute_BTYPE imm rhs lhs op
  | .ITYPE (imm, src, dst, op) => execute_ITYPE imm src dst op
  | .JAL (imm, dst) => execute_JAL imm dst
  | .JALR (imm, src, dst) => execute_JALR imm src dst
  | _ => pure (.Illegal_Instruction ())

def executeBody (x : instruction) := scalar (expand x)

end Quic.StreamLoss.RVBody
