import Models.RISCV64WordRAM
import Expected.QuicDerIntPutBaseline

noncomputable section
namespace Quic.DerIntPut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def fetchBytes : List (BitVec 8) :=
  [0x93, 0x06, 0x00, 0x02, 0x05, 0x48, 0x03, 0x47, 0x05, 0x00, 0x63, 0x86, 0x06, 0x01, 0x01, 0xe7, 0x05, 0x05, 0xfd, 0x16, 0xcd, 0xbf, 0x89, 0x47, 0x23, 0x80, 0xf5, 0x00, 0xb6, 0x87, 0x13, 0x08, 0x00, 0x08, 0x63, 0x69, 0x07, 0x01, 0x23, 0x81, 0x05, 0x00, 0x85, 0x07, 0xa3, 0x80, 0xf5, 0x00, 0x8d, 0x05, 0x21, 0xa0, 0xa3, 0x80, 0xf5, 0x00, 0x89, 0x05, 0x89, 0x07, 0x1c, 0xe2, 0x03, 0x47, 0x05, 0x00, 0x23, 0x80, 0xe5, 0x00, 0x05, 0x05, 0x85, 0x05, 0xfd, 0x16, 0xed, 0xfa, 0x01, 0x45, 0x82, 0x80, 0x01, 0x00]

def bodyLength : Nat := 82

def image : List UInt8 := fetchBytes.map UInt8.ofBitVec

def sites : List Nat := [0, 4, 6, 10, 14, 16, 18, 20, 22, 24, 28, 30, 34, 38, 42, 44, 48, 50, 52, 56, 58, 60, 62, 66, 70, 72, 74, 76, 78, 80]

def halfword (offset : Nat) : BitVec 16 :=
  fetchBytes[offset + 1]! ++ fetchBytes[offset]!

/-- The generated Sail expansions of the compressed forms reached in this leaf. -/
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
  | 0 => some (4, .ITYPE (32, r 0, r 13, .ADDI))
  | 4 => some (2, .ITYPE (1, r 0, r 16, .ADDI))
  | 6 => some (4, .LOAD (0, r 10, r 14, true, 1))
  | 10 => some (4, .BTYPE (12, r 16, r 13, .BEQ))
  | 14 => some (2, .BTYPE (8, r 0, r 14, .BNE))
  | 16 => some (2, .ITYPE (1, r 10, r 10, .ADDI))
  | 18 => some (2, .ITYPE (-1, r 13, r 13, .ADDI))
  | 20 => some (2, .JAL (-14, r 0))
  | 22 => some (2, .ITYPE (2, r 0, r 15, .ADDI))
  | 24 => some (4, .STORE (0, r 15, r 11, 1))
  | 28 => some (2, .RTYPE (r 13, r 0, r 15, .ADD))
  | 30 => some (4, .ITYPE (128, r 0, r 16, .ADDI))
  | 34 => some (4, .BTYPE (18, r 16, r 14, .BLTU))
  | 38 => some (4, .STORE (2, r 0, r 11, 1))
  | 42 => some (2, .ITYPE (1, r 15, r 15, .ADDI))
  | 44 => some (4, .STORE (1, r 15, r 11, 1))
  | 48 => some (2, .ITYPE (3, r 11, r 11, .ADDI))
  | 50 => some (2, .JAL (8, r 0))
  | 52 => some (4, .STORE (1, r 15, r 11, 1))
  | 56 => some (2, .ITYPE (2, r 11, r 11, .ADDI))
  | 58 => some (2, .ITYPE (2, r 15, r 15, .ADDI))
  | 60 => some (2, .STORE (0, r 15, r 12, 8))
  | 62 => some (4, .LOAD (0, r 10, r 14, true, 1))
  | 66 => some (4, .STORE (0, r 14, r 11, 1))
  | 70 => some (2, .ITYPE (1, r 10, r 10, .ADDI))
  | 72 => some (2, .ITYPE (1, r 11, r 11, .ADDI))
  | 74 => some (2, .ITYPE (-1, r 13, r 13, .ADDI))
  | 76 => some (2, .BTYPE (-14, r 0, r 13, .BNE))
  | 78 => some (2, .ITYPE (0, r 0, r 10, .ADDI))
  | 80 => some (2, .JALR (0, r 1, r 0))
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

/-- Aligned targets fetch a word. A compressed instruction at offset 2
within a word needs only its own halfword. The linked entry is word-aligned. -/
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
  | .MUL (rhs, lhs, dst, op) => execute_MUL rhs lhs dst op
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

end Quic.DerIntPut.RISCV64
