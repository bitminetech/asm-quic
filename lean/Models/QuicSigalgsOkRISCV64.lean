import Models.RISCV64WordRAM
import Expected.QuicSigalgsOkBaseline

noncomputable section
namespace Quic.SigalgsOk.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def fetchBytes : List (BitVec 8) :=
  [0x94, 0x61, 0x81, 0x48, 0x11, 0x47, 0x63, 0xe1, 0xe6, 0x04, 0x41, 0x67,
   0x7d, 0x17, 0x63, 0x6d, 0xd7, 0x02, 0x13, 0xf7, 0x16, 0x00, 0x0d, 0xeb,
   0x03, 0x47, 0x05, 0x00, 0x83, 0x47, 0x15, 0x00, 0x22, 0x07, 0x5d, 0x8f,
   0xf9, 0x16, 0x63, 0x91, 0xe6, 0x02, 0x09, 0x05, 0x03, 0x47, 0x05, 0x00,
   0x83, 0x47, 0x15, 0x00, 0x11, 0x48, 0x63, 0x15, 0x07, 0x01, 0x0d, 0x48,
   0x63, 0x85, 0x07, 0x01, 0xf9, 0x16, 0xe5, 0xf6, 0x11, 0xa0, 0x85, 0x48,
   0x23, 0x30, 0x16, 0x01, 0x01, 0x45, 0x82, 0x80, 0x75, 0x71]

def bodyLength : Nat := 80

def image : List UInt8 := fetchBytes.map UInt8.ofBitVec

def sites : List Nat := [0, 2, 4, 6, 10, 12, 14, 18, 22, 24, 28, 32, 34, 36, 38, 42, 44, 48, 52, 54, 58, 60, 64, 66, 68, 70, 72, 76, 78]

def halfword (offset : Nat) : BitVec 16 :=
  fetchBytes[offset + 1]! ++ fetchBytes[offset]!

abbrev r : BitVec 5 → regidx := .Regidx

def expandedAt : Nat → Option (Nat × instruction)
  | 0 => some (2, .LOAD (0, r 11, r 13, false, 8))
  | 2 => some (2, .ITYPE (0, r 0, r 17, .ADDI))
  | 4 => some (2, .ITYPE (4, r 0, r 14, .ADDI))
  | 6 => some (4, .BTYPE (66, r 14, r 13, .BLTU))
  | 10 => some (2, .UTYPE (16, r 14, .LUI))
  | 12 => some (2, .ITYPE (-1, r 14, r 14, .ADDI))
  | 14 => some (4, .BTYPE (58, r 13, r 14, .BLTU))
  | 18 => some (4, .ITYPE (1, r 13, r 14, .ANDI))
  | 22 => some (2, .BTYPE (50, r 0, r 14, .BNE))
  | 24 => some (4, .LOAD (0, r 10, r 14, true, 1))
  | 28 => some (4, .LOAD (1, r 10, r 15, true, 1))
  | 32 => some (2, .SHIFTIOP (8, r 14, r 14, .SLLI))
  | 34 => some (2, .RTYPE (r 15, r 14, r 14, .OR))
  | 36 => some (2, .ITYPE (-2, r 13, r 13, .ADDI))
  | 38 => some (4, .BTYPE (34, r 14, r 13, .BNE))
  | 42 => some (2, .ITYPE (2, r 10, r 10, .ADDI))
  | 44 => some (4, .LOAD (0, r 10, r 14, true, 1))
  | 48 => some (4, .LOAD (1, r 10, r 15, true, 1))
  | 52 => some (2, .ITYPE (4, r 0, r 16, .ADDI))
  | 54 => some (4, .BTYPE (10, r 16, r 14, .BNE))
  | 58 => some (2, .ITYPE (3, r 0, r 16, .ADDI))
  | 60 => some (4, .BTYPE (10, r 16, r 15, .BEQ))
  | 64 => some (2, .ITYPE (-2, r 13, r 13, .ADDI))
  | 66 => some (2, .BTYPE (-24, r 0, r 13, .BNE))
  | 68 => some (2, .JAL (4, r 0))
  | 70 => some (2, .ITYPE (1, r 0, r 17, .ADDI))
  | 72 => some (4, .STORE (0, r 17, r 12, 8))
  | 76 => some (2, .ITYPE (0, r 0, r 10, .ADDI))
  | 78 => some (2, .JALR (0, r 1, r 0))
  | _ => none

def expand (inst : instruction) : instruction :=
  let result := match inst with
    | .C_LD (imm, src, dst) => execute_C_LD imm src dst
    | .C_SD (imm, src, dst) => execute_C_SD imm src dst
    | .C_LI (imm, dst) => execute_C_LI imm dst
    | .C_BNEZ (imm, src) => execute_C_BNEZ imm src
    | .C_OR (dst, src) => execute_C_OR dst src
    | .C_BEQZ (imm, src) => execute_C_BEQZ imm src
    | .C_MV (rhs, dst) => execute_C_MV rhs dst
    | .C_LUI (imm, dst) => execute_C_LUI imm dst
    | .C_ADDI (imm, dst) => execute_C_ADDI imm dst
    | .C_ADD (rhs, dst) => execute_C_ADD rhs dst
    | .C_SLLI (imm, dst) => execute_C_SLLI imm dst
    | .C_J off => execute_C_J off
    | .C_JR src => execute_C_JR src
    | _ => .Illegal_Instruction ()
  match result with
  | .ExecuteAs expanded => expanded
  | _ => inst

def decodeAt (offset : Nat) : SailM (Nat × instruction) := do
  let low := halfword offset
  if isRVC low then
    return (2, expand (← encdec_compressed_backwards low))
  else
    return (4, ← encdec_backwards (halfword (offset + 2) ++ low))

def fetchDecode : SailM (Option (Nat × instruction)) := do
  match ← fetch () with
  | .F_Base word => return some (4, ← encdec_backwards word)
  | .F_RVC word => return some (2, expand (← encdec_compressed_backwards word))
  | _ => return none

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
def observed (width : Nat) (inst : instruction) : SailM Access := do
  let pc ← get_arch_pc ()
  let fetchWidth := if pc.toNat % 4 = 0 ∨ width = 4 then 4 else 2
  match inst with
  | .LOAD (imm, src, _, _, width) =>
    let ptr ← rX_bits src
    return ⟨pc, fetchWidth, some (ptr + sign_extend (m := 64) imm, width), none⟩
  | .STORE (imm, _, dst, width) =>
    let ptr ← rX_bits dst
    return ⟨pc, fetchWidth, none, some (ptr + sign_extend (m := 64) imm, width)⟩
  | _ => return ⟨pc, fetchWidth, none, none⟩

def fetchedStep : SailM (Option Access) := do
  match ← fetchDecode with
  | some (width, inst) =>
    let event ← observed width inst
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

end Quic.SigalgsOk.RISCV64
