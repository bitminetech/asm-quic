import Models.RISCV64WordRAM
import Expected.QuicExtUnderstoodBaseline

noncomputable section
namespace Quic.ExtUnderstood.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def fetchBytes : List (BitVec 8) :=
  [0x8c, 0x61, 0x8d, 0x42, 0x63, 0x9f, 0x55, 0x02, 0x83, 0x46, 0x05, 0x00,
   0x93, 0x02, 0x50, 0x05, 0x63, 0x99, 0x56, 0x02, 0x83, 0x46, 0x15, 0x00,
   0xf5, 0x42, 0x63, 0x94, 0x56, 0x02, 0x83, 0x46, 0x25, 0x00, 0x93, 0x02,
   0x50, 0x02, 0x63, 0xee, 0xd2, 0x00, 0x05, 0x47, 0x33, 0x17, 0xd7, 0x00,
   0xb7, 0x07, 0xa0, 0x00, 0x93, 0x87, 0xb7, 0x02, 0xba, 0x07, 0x7d, 0x8f,
   0x33, 0x35, 0xe0, 0x00, 0x11, 0xa0, 0x01, 0x45, 0x08, 0xe2, 0x01, 0x45,
   0x82, 0x80, 0x13, 0x00]

def bodyLength : Nat := 74

def image : List UInt8 := fetchBytes.map UInt8.ofBitVec

def sites : List Nat := [0, 2, 4, 8, 12, 16, 20, 24, 26, 30, 34, 38, 42, 44, 48, 52, 56, 58, 60, 64, 66, 68, 70, 72]

def halfword (offset : Nat) : BitVec 16 :=
  fetchBytes[offset + 1]! ++ fetchBytes[offset]!

/-- The generated Sail expansions of the compressed forms reached in this leaf. -/
def expand (inst : instruction) : instruction :=
  let result := match inst with
    | .C_LD (imm, src, dst) => execute_C_LD imm src dst
    | .C_SD (imm, src, dst) => execute_C_SD imm src dst
    | .C_LI (imm, dst) => execute_C_LI imm dst
    | .C_ADDI (imm, dst) => execute_C_ADDI imm dst
    | .C_ADD (rhs, dst) => execute_C_ADD rhs dst
    | .C_J offset => execute_C_J offset
    | .C_AND (rhs, dst) => execute_C_AND rhs dst
    | .C_SLLI (imm, dst) => execute_C_SLLI imm dst
    | .C_BNEZ (off, src) => execute_C_BNEZ off src
    | .C_BEQZ (off, src) => execute_C_BEQZ off src
    | .C_JR src => execute_C_JR src
    | _ => .Illegal_Instruction ()
  match result with
  | .ExecuteAs expanded => expanded
  | _ => inst

abbrev r : BitVec 5 → regidx := .Regidx

def expandedAt : Nat → Option (Nat × instruction)
  | 0 => some (2, .LOAD (0, r 11, r 11, false, 8))
  | 2 => some (2, .ITYPE (3, r 0, r 5, .ADDI))
  | 4 => some (4, .BTYPE (62, r 5, r 11, .BNE))
  | 8 => some (4, .LOAD (0, r 10, r 13, true, 1))
  | 12 => some (4, .ITYPE (85, r 0, r 5, .ADDI))
  | 16 => some (4, .BTYPE (50, r 5, r 13, .BNE))
  | 20 => some (4, .LOAD (1, r 10, r 13, true, 1))
  | 24 => some (2, .ITYPE (29, r 0, r 5, .ADDI))
  | 26 => some (4, .BTYPE (40, r 5, r 13, .BNE))
  | 30 => some (4, .LOAD (2, r 10, r 13, true, 1))
  | 34 => some (4, .ITYPE (37, r 0, r 5, .ADDI))
  | 38 => some (4, .BTYPE (28, r 13, r 5, .BLTU))
  | 42 => some (2, .ITYPE (1, r 0, r 14, .ADDI))
  | 44 => some (4, .RTYPE (r 13, r 14, r 14, .SLL))
  | 48 => some (4, .UTYPE (2560, r 15, .LUI))
  | 52 => some (4, .ITYPE (43, r 15, r 15, .ADDI))
  | 56 => some (2, .SHIFTIOP (14, r 15, r 15, .SLLI))
  | 58 => some (2, .RTYPE (r 15, r 14, r 14, .AND))
  | 60 => some (4, .RTYPE (r 14, r 0, r 10, .SLTU))
  | 64 => some (2, .JAL (4, r 0))
  | 66 => some (2, .ITYPE (0, r 0, r 10, .ADDI))
  | 68 => some (2, .STORE (0, r 10, r 12, 8))
  | 70 => some (2, .ITYPE (0, r 0, r 10, .ADDI))
  | 72 => some (2, .JALR (0, r 1, r 0))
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
  | .UTYPE (imm, dst, op) => execute_UTYPE imm dst op
  | .SHIFTIOP (imm, src, dst, op) => execute_SHIFTIOP imm src dst op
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

end Quic.ExtUnderstood.RISCV64
