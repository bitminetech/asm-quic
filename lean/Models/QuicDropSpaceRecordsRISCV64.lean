import Models.RISCV64StableRAM
import Models.RISCV64WordRAM
import Models.QuicDropSpaceRecordsLinked

noncomputable section
namespace Quic.DropSpaceRecords.RISCV64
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
  [⟨0, .compressed 0x7119, .C_ADDI16SP (-8)⟩,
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
   ⟨28, .compressed 0x8caa, .C_MV (r 25, r 10)⟩,
   ⟨30, .compressed 0x6184, .C_LD (0, c 3, c 1)⟩,
   ⟨32, .compressed 0x94e6, .C_ADD (r 9, r 25)⟩,
   ⟨34, .standard 0x0085b903, .LOAD (8, r 11, r 18, false, 8)⟩,
   ⟨38, .compressed 0x4981, .C_LI (0, r 19)⟩,
   ⟨40, .standard 0x7ff48f93, .ITYPE (2047, r 9, r 31, .ADDI)⟩,
   ⟨44, .standard 0x0a9fb283, .LOAD (169, r 31, r 5, false, 8)⟩,
   ⟨48, .standard 0x0659fa63, .BTYPE (116, r 5, r 19, .BGEU)⟩,
   ⟨52, .compressed 0x854e, .C_MV (r 10, r 19)⟩,
   ⟨54, .compressed 0xf8aa, .C_SDSP (14, r 10)⟩,
   ⟨56, .compressed 0x8526, .C_MV (r 10, r 9)⟩,
   ⟨58, .compressed 0x188c, .C_ADDI4SPN (c 3, 28)⟩,
   ⟨60, .compressed 0x18b0, .C_ADDI4SPN (c 4, 30)⟩,
   ⟨62, .standard 0xd23ff0ef, .JAL (-734, r 1)⟩,
   ⟨66, .compressed 0x7566, .C_LDSP (15, r 10)⟩,
   ⟨68, .compressed 0x9566, .C_ADD (r 10, r 25)⟩,
   ⟨70, .compressed 0x0985, .C_ADDI (1, r 19)⟩,
   ⟨72, .standard 0x01053a03, .LOAD (16, r 10, r 20, false, 8)⟩,
   ⟨76, .standard 0x01000337, .UTYPE (4096, r 6, .LUI)⟩,
   ⟨80, .standard 0x006a72b3, .RTYPE (r 6, r 20, r 5, .AND)⟩,
   ⟨84, .standard 0xfc028ae3, .BTYPE (-44, r 0, r 5, .BEQ)⟩,
   ⟨88, .standard 0x010a5293, .SHIFTIOP (16, r 20, r 5, .SRLI)⟩,
   ⟨92, .standard 0x0ff2f293, .ITYPE (255, r 5, r 5, .ANDI)⟩,
   ⟨96, .standard 0xfd2294e3, .BTYPE (-56, r 18, r 5, .BNE)⟩,
   ⟨100, .compressed 0x82d2, .C_MV (r 5, r 20)⟩,
   ⟨102, .standard 0xff000fb7, .UTYPE (1044480, r 31, .LUI)⟩,
   ⟨106, .compressed 0x1ffd, .C_ADDI (-1, r 31)⟩,
   ⟨108, .standard 0x01f2f2b3, .RTYPE (r 31, r 5, r 5, .AND)⟩,
   ⟨112, .standard 0x00553823, .STORE (16, r 5, r 10, 8)⟩,
   ⟨116, .standard 0x018a5293, .SHIFTIOP (24, r 20, r 5, .SRLI)⟩,
   ⟨120, .standard 0x0042f293, .ITYPE (4, r 5, r 5, .ANDI)⟩,
   ⟨124, .standard 0xfa0286e3, .BTYPE (-84, r 0, r 5, .BEQ)⟩,
   ⟨128, .compressed 0x6341, .C_LUI (16, r 6)⟩,
   ⟨130, .compressed 0x137d, .C_ADDI (-1, r 6)⟩,
   ⟨132, .standard 0x006a72b3, .RTYPE (r 6, r 20, r 5, .AND)⟩,
   ⟨136, .standard 0x7ff48f93, .ITYPE (2047, r 9, r 31, .ADDI)⟩,
   ⟨140, .standard 0x0b1fb383, .LOAD (177, r 31, r 7, false, 8)⟩,
   ⟨144, .standard 0x40538e33, .RTYPE (r 5, r 7, r 28, .SUB)⟩,
   ⟨148, .standard 0x0053f363, .BTYPE (6, r 5, r 7, .BGEU)⟩,
   ⟨152, .compressed 0x4e01, .C_LI (0, r 28)⟩,
   ⟨154, .standard 0x7ff48f93, .ITYPE (2047, r 9, r 31, .ADDI)⟩,
   ⟨158, .standard 0x0bcfb8a3, .STORE (177, r 28, r 31, 8)⟩,
   ⟨162, .compressed 0xb759, .C_J (-61)⟩,
   ⟨164, .compressed 0x85ca, .C_MV (r 11, r 18)⟩,
   ⟨166, .compressed 0xf8ae, .C_SDSP (14, r 11)⟩,
   ⟨168, .compressed 0x1888, .C_ADDI4SPN (c 2, 28)⟩,
   ⟨170, .compressed 0x18ac, .C_ADDI4SPN (c 3, 30)⟩,
   ⟨172, .standard 0xd64ff0ef, .JAL (-2716, r 1)⟩,
   ⟨176, .compressed 0x7566, .C_LDSP (15, r 10)⟩,
   ⟨178, .compressed 0x9526, .C_ADD (r 10, r 9)⟩,
   ⟨180, .standard 0x1e053423, .STORE (488, r 0, r 10, 8)⟩,
   ⟨184, .standard 0x7ff48f93, .ITYPE (2047, r 9, r 31, .ADDI)⟩,
   ⟨188, .standard 0x0a9fb283, .LOAD (169, r 31, r 5, false, 8)⟩,
   ⟨192, .standard 0x00028b63, .BTYPE (22, r 0, r 5, .BEQ)⟩,
   ⟨196, .standard 0x7ff48f93, .ITYPE (2047, r 9, r 31, .ADDI)⟩,
   ⟨200, .standard 0x091fb583, .LOAD (145, r 31, r 11, false, 8)⟩,
   ⟨204, .standard 0x099f8513, .ITYPE (153, r 31, r 10, .ADDI)⟩,
   ⟨208, .compressed 0x95e6, .C_ADD (r 11, r 25)⟩,
   ⟨210, .standard 0xeffff0ef, .JAL (-258, r 1)⟩,
   ⟨214, .compressed 0x4501, .C_LI (0, r 10)⟩,
   ⟨216, .compressed 0x6082, .C_LDSP (0, r 1)⟩,
   ⟨218, .compressed 0x6422, .C_LDSP (1, r 8)⟩,
   ⟨220, .compressed 0x64c2, .C_LDSP (2, r 9)⟩,
   ⟨222, .compressed 0x6962, .C_LDSP (3, r 18)⟩,
   ⟨224, .compressed 0x7982, .C_LDSP (4, r 19)⟩,
   ⟨226, .compressed 0x7a22, .C_LDSP (5, r 20)⟩,
   ⟨228, .compressed 0x7ac2, .C_LDSP (6, r 21)⟩,
   ⟨230, .compressed 0x7b62, .C_LDSP (7, r 22)⟩,
   ⟨232, .compressed 0x6b86, .C_LDSP (8, r 23)⟩,
   ⟨234, .compressed 0x6c26, .C_LDSP (9, r 24)⟩,
   ⟨236, .compressed 0x6cc6, .C_LDSP (10, r 25)⟩,
   ⟨238, .compressed 0x6d66, .C_LDSP (11, r 26)⟩,
   ⟨240, .compressed 0x7d86, .C_LDSP (12, r 27)⟩,
   ⟨242, .compressed 0x6109, .C_ADDI16SP 8⟩,
   ⟨244, .compressed 0x8082, .C_JR (r 1)⟩]

def bytes : List (BitVec 8) := sites.flatMap (fun site => site.encoding.bytes)

def halfword (offset : Nat) : BitVec 16 :=
  if offset = 246 then 0x0013 else bytes[offset+1]! ++ bytes[offset]!

def decode (offset : Nat) : SailM instruction :=
  if isRVC (halfword offset) then encdec_compressed_backwards (halfword offset)
  else encdec_backwards (halfword (offset+2) ++ halfword offset)

def fetchDecode : SailM (Option instruction) := do
  match ← fetch () with
  | .F_RVC word => return some (← encdec_compressed_backwards word)
  | .F_Base word => return some (← encdec_backwards word)
  | _ => return none

def PartitionExpected : Prop :=
  bytes.length = 246 ∧
  ((sites.map fun site => site.encoding.bytes.length).scanl Nat.add 0) =
    sites.map Site.offset ++ [246]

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
  | .MUL (rhs, lhs, dst, op) => execute_MUL rhs lhs dst op
  | .BTYPE (imm, rhs, lhs, op) => execute_BTYPE imm rhs lhs op
  | .ITYPE (imm, src, dst, op) => execute_ITYPE imm src dst op
  | .JAL (imm, dst) => execute_JAL imm dst
  | .JALR (imm, src, dst) => execute_JALR imm src dst
  | _ => pure (.Illegal_Instruction ())

def executeBody (x : instruction) := scalar (expand x)

end Quic.DropSpaceRecords.RISCV64
