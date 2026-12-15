import Models.RISCV64StableRAM
import Models.RISCV64WordRAM
import Models.QuicHistoryReserveImages

noncomputable section
namespace Quic.HistoryReserve.RVBody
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
   ⟨28, .compressed 0x8caa, .C_MV (r 25, r 10)⟩,
   ⟨30, .compressed 0x6584, .C_LD (1, c 3, c 1)⟩,
   ⟨32, .standard 0x10048c63, .BTYPE (280, r 0, r 9, .BEQ)⟩,
   ⟨36, .standard 0x3b8cb283, .LOAD (952, r 25, r 5, false, 8)⟩,
   ⟨40, .standard 0x1092ea63, .BTYPE (276, r 9, r 5, .BLTU)⟩,
   ⟨44, .standard 0x0005b903, .LOAD (0, r 11, r 18, false, 8)⟩,
   ⟨48, .compressed 0x9966, .C_ADD (r 18, r 25)⟩,
   ⟨50, .standard 0x7ff90f93, .ITYPE (2047, r 18, r 31, .ADDI)⟩,
   ⟨54, .standard 0x091fb283, .LOAD (145, r 31, r 5, false, 8)⟩,
   ⟨58, .compressed 0x92e6, .C_ADD (r 5, r 25)⟩,
   ⟨60, .standard 0x7ff90f93, .ITYPE (2047, r 18, r 31, .ADDI)⟩,
   ⟨64, .standard 0x099fb303, .LOAD (153, r 31, r 6, false, 8)⟩,
   ⟨68, .compressed 0x031e, .C_SLLI (7, r 6)⟩,
   ⟨70, .standard 0x006289b3, .RTYPE (r 6, r 5, r 19, .ADD)⟩,
   ⟨74, .standard 0x0009ba03, .LOAD (0, r 19, r 20, false, 8)⟩,
   ⟨78, .standard 0x0089ba83, .LOAD (8, r 19, r 21, false, 8)⟩,
   ⟨82, .standard 0x0109bb03, .LOAD (16, r 19, r 22, false, 8)⟩,
   ⟨86, .standard 0x416a83b3, .RTYPE (r 22, r 21, r 7, .SUB)⟩,
   ⟨90, .standard 0x0c93ff63, .BTYPE (222, r 9, r 7, .BGEU)⟩,
   ⟨94, .standard 0x7ff90f93, .ITYPE (2047, r 18, r 31, .ADDI)⟩,
   ⟨98, .standard 0x0a1fbe03, .LOAD (161, r 31, r 28, false, 8)⟩,
   ⟨102, .standard 0x7ff90f93, .ITYPE (2047, r 18, r 31, .ADDI)⟩,
   ⟨106, .standard 0x0a9fbe83, .LOAD (169, r 31, r 29, false, 8)⟩,
   ⟨110, .compressed 0x0e1e, .C_SLLI (7, r 28)⟩,
   ⟨112, .compressed 0x9e16, .C_ADD (r 28, r 5)⟩,
   ⟨114, .standard 0x014c8bb3, .RTYPE (r 20, r 25, r 23, .ADD)⟩,
   ⟨118, .standard 0x020e8563, .BTYPE (42, r 0, r 29, .BEQ)⟩,
   ⟨122, .standard 0x010e3f03, .LOAD (16, r 28, r 30, false, 8)⟩,
   ⟨126, .standard 0x018f5f13, .SHIFTIOP (24, r 30, r 30, .SRLI)⟩,
   ⟨130, .standard 0x003f7f13, .ITYPE (3, r 30, r 30, .ANDI)⟩,
   ⟨134, .compressed 0x4f8d, .C_LI (3, r 31)⟩,
   ⟨136, .standard 0x01ff1563, .BTYPE (10, r 31, r 30, .BNE)⟩,
   ⟨140, .standard 0x008e3f03, .LOAD (8, r 28, r 30, false, 8)⟩,
   ⟨144, .compressed 0xa811, .C_J (10)⟩,
   ⟨146, .standard 0x080e0e13, .ITYPE (128, r 28, r 28, .ADDI)⟩,
   ⟨150, .standard 0x013e1363, .BTYPE (6, r 19, r 28, .BNE)⟩,
   ⟨154, .compressed 0x8e16, .C_MV (r 28, r 5)⟩,
   ⟨156, .compressed 0x1efd, .C_ADDI (-1, r 29)⟩,
   ⟨158, .compressed 0xbfe1, .C_J (-20)⟩,
   ⟨160, .compressed 0x4b01, .C_LI (0, r 22)⟩,
   ⟨162, .compressed 0xa811, .C_J (10)⟩,
   ⟨164, .standard 0x000b0963, .BTYPE (18, r 0, r 22, .BEQ)⟩,
   ⟨168, .standard 0x008bb283, .LOAD (8, r 23, r 5, false, 8)⟩,
   ⟨172, .standard 0x01e2f563, .BTYPE (10, r 30, r 5, .BGEU)⟩,
   ⟨176, .compressed 0x0be1, .C_ADDI (24, r 23)⟩,
   ⟨178, .compressed 0x1b7d, .C_ADDI (-1, r 22)⟩,
   ⟨180, .compressed 0xbfc5, .C_J (-8)⟩,
   ⟨182, .standard 0x01648333, .RTYPE (r 22, r 9, r 6, .ADD)⟩,
   ⟨186, .compressed 0x8c52, .C_MV (r 24, r 20)⟩,
   ⟨188, .standard 0x026af963, .BTYPE (50, r 6, r 21, .BGEU)⟩,
   ⟨192, .compressed 0x42e1, .C_LI (24, r 5)⟩,
   ⟨194, .standard 0x02530533, .MUL (r 5, r 6, r 10, ⟨.Low, .Signed, .Signed⟩)⟩,
   ⟨198, .compressed 0xf8aa, .C_SDSP (14, r 10)⟩,
   ⟨200, .compressed 0x8566, .C_MV (r 10, r 25)⟩,
   ⟨202, .compressed 0x188c, .C_ADDI4SPN (c 3, 28)⟩,
   ⟨204, .compressed 0x18b0, .C_ADDI4SPN (c 4, 30)⟩,
   ⟨206, .standard 0xd32f00ef, .JAL (-64206, r 1)⟩,
   ⟨210, .compressed 0x7566, .C_LDSP (15, r 10)⟩,
   ⟨212, .compressed 0xc525, .C_BEQZ (52, c 2)⟩,
   ⟨214, .compressed 0x8c2a, .C_MV (r 24, r 10)⟩,
   ⟨216, .standard 0x018c82b3, .RTYPE (r 24, r 25, r 5, .ADD)⟩,
   ⟨220, .standard 0xff02e303, .LOAD (-16, r 5, r 6, true, 4)⟩,
   ⟨224, .compressed 0x4285, .C_LI (1, r 5)⟩,
   ⟨226, .standard 0x006292b3, .RTYPE (r 6, r 5, r 5, .SLL)⟩,
   ⟨230, .compressed 0x12c1, .C_ADDI (-16, r 5)⟩,
   ⟨232, .compressed 0x4361, .C_LI (24, r 6)⟩,
   ⟨234, .standard 0x0262dab3, .DIV (r 6, r 5, r 21, true)⟩,
   ⟨238, .standard 0x018c82b3, .RTYPE (r 24, r 25, r 5, .ADD)⟩,
   ⟨242, .standard 0x03728563, .BTYPE (42, r 23, r 5, .BEQ)⟩,
   ⟨246, .compressed 0x835a, .C_MV (r 6, r 22)⟩,
   ⟨248, .standard 0x02030263, .BTYPE (36, r 0, r 6, .BEQ)⟩,
   ⟨252, .standard 0x000bb383, .LOAD (0, r 23, r 7, false, 8)⟩,
   ⟨256, .standard 0x008bbe03, .LOAD (8, r 23, r 28, false, 8)⟩,
   ⟨260, .standard 0x010bbe83, .LOAD (16, r 23, r 29, false, 8)⟩,
   ⟨264, .standard 0x0072b023, .STORE (0, r 7, r 5, 8)⟩,
   ⟨268, .standard 0x01c2b423, .STORE (8, r 28, r 5, 8)⟩,
   ⟨272, .standard 0x01d2b823, .STORE (16, r 29, r 5, 8)⟩,
   ⟨276, .compressed 0x0be1, .C_ADDI (24, r 23)⟩,
   ⟨278, .compressed 0x02e1, .C_ADDI (24, r 5)⟩,
   ⟨280, .compressed 0x137d, .C_ADDI (-1, r 6)⟩,
   ⟨282, .compressed 0xbff9, .C_J (-17)⟩,
   ⟨284, .standard 0x0189b023, .STORE (0, r 24, r 19, 8)⟩,
   ⟨288, .standard 0x0159b423, .STORE (8, r 21, r 19, 8)⟩,
   ⟨292, .standard 0x0169b823, .STORE (16, r 22, r 19, 8)⟩,
   ⟨296, .standard 0x018a0863, .BTYPE (16, r 24, r 20, .BEQ)⟩,
   ⟨300, .compressed 0x8552, .C_MV (r 10, r 20)⟩,
   ⟨302, .compressed 0xe12a, .C_SDSP (16, r 10)⟩,
   ⟨304, .compressed 0x010c, .C_ADDI4SPN (c 3, 32)⟩,
   ⟨306, .compressed 0x8566, .C_MV (r 10, r 25)⟩,
   ⟨308, .standard 0xdbcf00ef, .JAL (-64068, r 1)⟩,
   ⟨312, .compressed 0x4501, .C_LI (0, r 10)⟩,
   ⟨314, .compressed 0xa011, .C_J (2)⟩,
   ⟨316, .compressed 0x4505, .C_LI (1, r 10)⟩,
   ⟨318, .compressed 0x6082, .C_LDSP (0, r 1)⟩,
   ⟨320, .compressed 0x6422, .C_LDSP (1, r 8)⟩,
   ⟨322, .compressed 0x64c2, .C_LDSP (2, r 9)⟩,
   ⟨324, .compressed 0x6962, .C_LDSP (3, r 18)⟩,
   ⟨326, .compressed 0x7982, .C_LDSP (4, r 19)⟩,
   ⟨328, .compressed 0x7a22, .C_LDSP (5, r 20)⟩,
   ⟨330, .compressed 0x7ac2, .C_LDSP (6, r 21)⟩,
   ⟨332, .compressed 0x7b62, .C_LDSP (7, r 22)⟩,
   ⟨334, .compressed 0x6b86, .C_LDSP (8, r 23)⟩,
   ⟨336, .compressed 0x6c26, .C_LDSP (9, r 24)⟩,
   ⟨338, .compressed 0x6cc6, .C_LDSP (10, r 25)⟩,
   ⟨340, .compressed 0x6d66, .C_LDSP (11, r 26)⟩,
   ⟨342, .compressed 0x7d86, .C_LDSP (12, r 27)⟩,
   ⟨344, .compressed 0x6149, .C_ADDI16SP (9)⟩,
   ⟨346, .compressed 0x8082, .C_JR (r 1)⟩]

def bytes : List (BitVec 8) := sites.flatMap (fun site => site.encoding.bytes)

def halfword (offset : Nat) : BitVec 16 :=
  if offset = 348 then 0 else bytes[offset+1]! ++ bytes[offset]!

def decode (offset : Nat) : SailM instruction :=
  if isRVC (halfword offset) then encdec_compressed_backwards (halfword offset)
  else encdec_backwards (halfword (offset+2) ++ halfword offset)

def fetchDecode : SailM (Option instruction) := do
  match ← fetch () with
  | .F_RVC word => return some (← encdec_compressed_backwards word)
  | .F_Base word => return some (← encdec_backwards word)
  | _ => return none

def PartitionExpected : Prop :=
  bytes.length = 348 ∧
  ((sites.map fun site => site.encoding.bytes.length).scanl Nat.add 0) =
    sites.map Site.offset ++ [348]

def DecodeExpected : Prop :=
  ∀ (m : RAMMachine) (site : Site), site ∈ sites →
    (currentlyEnabled .Ext_Zca).run m = .ok true m →
    (currentlyEnabled .Ext_M).run m = .ok true m →
    (currentlyEnabled .Ext_Zmmul).run m = .ok true m →
    (currentlyEnabled .Ext_Zicfilp).run m = .ok false m →
    (decode site.offset).run m = .ok site.decoded m

def FetchExpected : Prop :=
  ∀ (mapping : LinuxMapping) (m : RAMMachine) (pc : Address) (site : Site),
    site ∈ sites → m.regs.get? .PC = some pc →
    Sail.BitVec.access pc 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run m = .ok true m →
    (currentlyEnabled .Ext_M).run m = .ok true m →
    (currentlyEnabled .Ext_Zmmul).run m = .ok true m →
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

end Quic.HistoryReserve.RVBody
