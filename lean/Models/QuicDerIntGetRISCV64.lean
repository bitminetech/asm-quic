import Models.RISCV64WordRAM
import Expected.QuicDerIntGetBaseline

noncomputable section
namespace Quic.DerIntGet.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def fetchBytes : List (BitVec 8) :=
  [0x83, 0xb2, 0x05, 0x01, 0x13, 0x03, 0x80, 0x00, 0x63, 0xe2, 0x62, 0x0e, 0x83, 0xb2, 0x85, 0x01,
   0x13, 0x03, 0x00, 0x02, 0x63, 0xec, 0x62, 0x0c, 0x03, 0xb7, 0x85, 0x00, 0x83, 0xb7, 0x05, 0x00,
   0x63, 0xe0, 0xe7, 0x0c, 0xb3, 0x87, 0xe7, 0x40, 0x93, 0x02, 0x30, 0x00, 0x63, 0xea, 0x57, 0x0a,
   0x33, 0x05, 0xe5, 0x00, 0x83, 0x42, 0x05, 0x00, 0x13, 0x03, 0x20, 0x00, 0x63, 0x92, 0x62, 0x0a,
   0x03, 0x48, 0x15, 0x00, 0x63, 0x0e, 0x08, 0x08, 0x93, 0x02, 0x10, 0x02, 0x63, 0xea, 0x02, 0x09,
   0x93, 0x87, 0xe7, 0xff, 0x63, 0xe6, 0x07, 0x09, 0x13, 0x05, 0x25, 0x00, 0x83, 0x42, 0x05, 0x00,
   0x13, 0x03, 0x00, 0x08, 0x63, 0xfe, 0x62, 0x06, 0x63, 0x9c, 0x02, 0x00, 0x93, 0x03, 0x10, 0x00,
   0x63, 0x08, 0x78, 0x06, 0x83, 0x42, 0x15, 0x00, 0x63, 0xe4, 0x62, 0x06, 0x6f, 0x00, 0xc0, 0x00,
   0x93, 0x02, 0x00, 0x02, 0x63, 0xee, 0x02, 0x05, 0x33, 0x07, 0x07, 0x01, 0x13, 0x07, 0x27, 0x00,
   0x23, 0x30, 0xe6, 0x00, 0x93, 0x02, 0x10, 0x02, 0x63, 0x16, 0x58, 0x00, 0x13, 0x05, 0x15, 0x00,
   0x13, 0x08, 0xf8, 0xff, 0x93, 0x07, 0x00, 0x02, 0xb3, 0x87, 0x07, 0x41, 0x63, 0x8a, 0x07, 0x00,
   0x23, 0x80, 0x06, 0x00, 0x93, 0x86, 0x16, 0x00, 0x93, 0x87, 0xf7, 0xff, 0xe3, 0x9a, 0x07, 0xfe,
   0x83, 0x42, 0x05, 0x00, 0x23, 0x80, 0x56, 0x00, 0x13, 0x05, 0x15, 0x00, 0x93, 0x86, 0x16, 0x00,
   0x13, 0x08, 0xf8, 0xff, 0xe3, 0x16, 0x08, 0xfe, 0x13, 0x05, 0x00, 0x00, 0x67, 0x80, 0x00, 0x00,
   0x23, 0x30, 0x06, 0x00, 0x13, 0x05, 0x00, 0x00, 0x67, 0x80, 0x00, 0x00, 0x13, 0x05, 0x10, 0x00,
   0x67, 0x80, 0x00, 0x00]

def bodyLength : Nat := 244

def image : List UInt8 := fetchBytes.map UInt8.ofBitVec

def sites : List Nat := [0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 60, 64, 68, 72, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 128, 132, 136, 140, 144, 148, 152, 156, 160, 164, 168, 172, 176, 180, 184, 188, 192, 196, 200, 204, 208, 212, 216, 220, 224, 228, 232, 236, 240]

def halfword (offset : Nat) : BitVec 16 :=
  fetchBytes[offset + 1]! ++ fetchBytes[offset]!

/-- The Sail expansion cases for decoding a fetched compressed instruction. -/
def expand (inst : instruction) : instruction :=
  let result := match inst with
    | .C_MV (src, dst) => execute_C_MV src dst
    | .C_SD (imm, src, dst) => execute_C_SD imm src dst
    | .C_LI (imm, dst) => execute_C_LI imm dst
    | .C_ADDI (imm, dst) => execute_C_ADDI imm dst
    | .C_ADD (rhs, dst) => execute_C_ADD rhs dst
    | .C_J offset => execute_C_J offset
    | .C_ANDI (imm, dst) => execute_C_ANDI imm dst
    | .C_BNEZ (off, src) => execute_C_BNEZ off src
    | .C_BEQZ (off, src) => execute_C_BEQZ off src
    | .C_JR src => execute_C_JR src
    | _ => .Illegal_Instruction ()
  match result with
  | .ExecuteAs expanded => expanded
  | _ => inst

abbrev r : BitVec 5 → regidx := .Regidx

def expandedAt : Nat → Option (Nat × instruction)
  | 0 => some (4, .LOAD (16, r 11, r 5, false, 8))
  | 4 => some (4, .ITYPE (8, r 0, r 6, .ADDI))
  | 8 => some (4, .BTYPE (228, r 6, r 5, .BLTU))
  | 12 => some (4, .LOAD (24, r 11, r 5, false, 8))
  | 16 => some (4, .ITYPE (32, r 0, r 6, .ADDI))
  | 20 => some (4, .BTYPE (216, r 6, r 5, .BLTU))
  | 24 => some (4, .LOAD (8, r 11, r 14, false, 8))
  | 28 => some (4, .LOAD (0, r 11, r 15, false, 8))
  | 32 => some (4, .BTYPE (192, r 14, r 15, .BLTU))
  | 36 => some (4, .RTYPE (r 14, r 15, r 15, .SUB))
  | 40 => some (4, .ITYPE (3, r 0, r 5, .ADDI))
  | 44 => some (4, .BTYPE (180, r 5, r 15, .BLTU))
  | 48 => some (4, .RTYPE (r 14, r 10, r 10, .ADD))
  | 52 => some (4, .LOAD (0, r 10, r 5, true, 1))
  | 56 => some (4, .ITYPE (2, r 0, r 6, .ADDI))
  | 60 => some (4, .BTYPE (164, r 6, r 5, .BNE))
  | 64 => some (4, .LOAD (1, r 10, r 16, true, 1))
  | 68 => some (4, .BTYPE (156, r 0, r 16, .BEQ))
  | 72 => some (4, .ITYPE (33, r 0, r 5, .ADDI))
  | 76 => some (4, .BTYPE (148, r 16, r 5, .BLTU))
  | 80 => some (4, .ITYPE ((-2), r 15, r 15, .ADDI))
  | 84 => some (4, .BTYPE (140, r 16, r 15, .BLTU))
  | 88 => some (4, .ITYPE (2, r 10, r 10, .ADDI))
  | 92 => some (4, .LOAD (0, r 10, r 5, true, 1))
  | 96 => some (4, .ITYPE (128, r 0, r 6, .ADDI))
  | 100 => some (4, .BTYPE (124, r 6, r 5, .BGEU))
  | 104 => some (4, .BTYPE (24, r 0, r 5, .BNE))
  | 108 => some (4, .ITYPE (1, r 0, r 7, .ADDI))
  | 112 => some (4, .BTYPE (112, r 7, r 16, .BEQ))
  | 116 => some (4, .LOAD (1, r 10, r 5, true, 1))
  | 120 => some (4, .BTYPE (104, r 6, r 5, .BLTU))
  | 124 => some (4, .JAL (12, r 0))
  | 128 => some (4, .ITYPE (32, r 0, r 5, .ADDI))
  | 132 => some (4, .BTYPE (92, r 16, r 5, .BLTU))
  | 136 => some (4, .RTYPE (r 16, r 14, r 14, .ADD))
  | 140 => some (4, .ITYPE (2, r 14, r 14, .ADDI))
  | 144 => some (4, .STORE (0, r 14, r 12, 8))
  | 148 => some (4, .ITYPE (33, r 0, r 5, .ADDI))
  | 152 => some (4, .BTYPE (12, r 5, r 16, .BNE))
  | 156 => some (4, .ITYPE (1, r 10, r 10, .ADDI))
  | 160 => some (4, .ITYPE ((-1), r 16, r 16, .ADDI))
  | 164 => some (4, .ITYPE (32, r 0, r 15, .ADDI))
  | 168 => some (4, .RTYPE (r 16, r 15, r 15, .SUB))
  | 172 => some (4, .BTYPE (20, r 0, r 15, .BEQ))
  | 176 => some (4, .STORE (0, r 0, r 13, 1))
  | 180 => some (4, .ITYPE (1, r 13, r 13, .ADDI))
  | 184 => some (4, .ITYPE ((-1), r 15, r 15, .ADDI))
  | 188 => some (4, .BTYPE ((-12), r 0, r 15, .BNE))
  | 192 => some (4, .LOAD (0, r 10, r 5, true, 1))
  | 196 => some (4, .STORE (0, r 5, r 13, 1))
  | 200 => some (4, .ITYPE (1, r 10, r 10, .ADDI))
  | 204 => some (4, .ITYPE (1, r 13, r 13, .ADDI))
  | 208 => some (4, .ITYPE ((-1), r 16, r 16, .ADDI))
  | 212 => some (4, .BTYPE ((-20), r 0, r 16, .BNE))
  | 216 => some (4, .ITYPE (0, r 0, r 10, .ADDI))
  | 220 => some (4, .JALR (0, r 1, r 0))
  | 224 => some (4, .STORE (0, r 0, r 12, 8))
  | 228 => some (4, .ITYPE (0, r 0, r 10, .ADDI))
  | 232 => some (4, .JALR (0, r 1, r 0))
  | 236 => some (4, .ITYPE (1, r 0, r 10, .ADDI))
  | 240 => some (4, .JALR (0, r 1, r 0))
  | _ => none

def decodeAt (offset : Nat) : SailM (Nat × instruction) := do
  let low := halfword offset
  if isRVC low then
    return (2, expand (← encdec_compressed_backwards low))
  else
    return (4, expand (← encdec_backwards (halfword (offset + 2) ++ low)))

def ImagePartitionExpected : Prop :=
  ((sites.map fun i => (expandedAt i).get!.1).scanl Nat.add 0) = sites ++ [bodyLength]

def DecodeExpected : Prop :=
  ∀ (m : RAMMachine) (offset : Nat), offset ∈ sites →
    (currentlyEnabled .Ext_Zca).run m = .ok true m →
    (currentlyEnabled .Ext_Zicfilp).run m = .ok false m →
    m.regs.get? .misa = some 0x800000000014112d#64 →
    (decodeAt offset).run m = .ok (expandedAt offset).get! m

/-- The linked entry and every instruction site are word-aligned. -/
def FetchExtentExpected : Prop :=
  ∀ offset ∈ sites,
    let width := if offset % 4 = 0 ∨ isRVC (halfword offset) = false then 4 else 2
    offset % 2 = 0 ∧ offset + width ≤ fetchBytes.length

def fetchDecode : SailM (Option (Nat × instruction)) := do
  match ← fetch () with
  | .F_RVC word => return some (2, expand (← encdec_compressed_backwards word))
  | .F_Base word => return some (4, expand (← encdec_backwards word))
  | _ => return none

def FetchDecodeExpected : Prop :=
  ∀ (mapping : LinuxMapping) (m : RAMMachine) (pc : Address) (offset : Nat),
    offset ∈ sites →
    m.regs.get? .PC = some pc →
    Sail.BitVec.access pc 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run m = .ok true m →
    (currentlyEnabled .Ext_Zicfilp).run m = .ok false m →
    m.regs.get? .misa = some 0x800000000014112d#64 →
    InitialFetchGranules mapping m pc (halfword offset) (halfword (offset + 2)) →
    fetchDecode.run m = .ok (expandedAt offset) m

def scalar : instruction → SailM ExecutionResult
  | .LOAD (imm, src, dst, unsigned, width) => execute_LOAD imm src dst unsigned width
  | .STORE (imm, src, dst, width) => execute_STORE imm src dst width
  | .RTYPE (rhs, lhs, dst, op) => execute_RTYPE rhs lhs dst op
  | .BTYPE (offset, rhs, lhs, op) => execute_BTYPE offset rhs lhs op
  | .ITYPE (imm, src, dst, op) => execute_ITYPE imm src dst op
  | .JAL (offset, dst) => execute_JAL offset dst
  | .JALR (offset, src, dst) => execute_JALR offset src dst
  | _ => pure (.Illegal_Instruction ())

/-- Data observations are taken from the decoded instruction's register operands. -/
def observed (inst : instruction) : SailM Access := do
  let pc ← get_arch_pc ()
  match inst with
  | .LOAD (imm, src, _, _, width) =>
    let ptr ← rX_bits src
    return ⟨pc, some (ptr + sign_extend (m := 64) imm, width), none⟩
  | .STORE (imm, _, dst, width) =>
    let ptr ← rX_bits dst
    return ⟨pc, none, some (ptr + sign_extend (m := 64) imm, width)⟩
  | _ => return ⟨pc, none, none⟩

def fetchedStep : SailM (Option Access) := do
  match ← fetchDecode with
  | some (width, inst) =>
    let event ← observed inst
    if ← retireDecoded scalar width inst then return some event else return none
  | none => return none

inductive Executes : List Access → RAMMachine → RAMMachine → Prop where
  | stop (s : RAMMachine) : Executes [] s s
  | next {events : List Access} {s t u : RAMMachine} {e : Access}
      (atPC : s.regs.get? .PC = some e.pc)
      (step : fetchedStep.run s = .ok (some e) t)
      (tail : Executes events t u) :
      Executes (e :: events) s u

def setPCs (s : RAMMachine) (pc : Address) : RAMMachine :=
  put (put s .nextPC pc) .PC pc

def advance (s : RAMMachine) (reg : Register) (w : RegisterType reg) (pc : Address) : RAMMachine :=
  put (put (put s .nextPC pc) reg w) .PC pc

end Quic.DerIntGet.RISCV64
