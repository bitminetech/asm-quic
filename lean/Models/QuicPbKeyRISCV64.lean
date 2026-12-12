import Models.RISCV64WordRAM
import Expected.QuicPbKeyBaseline

noncomputable section
namespace Quic.PbKey.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def fetchBytes : List (BitVec 8) :=
  [0x8c, 0x61, 0x11, 0x48, 0x63, 0xef, 0x05, 0x03, 0x83, 0x46, 0x05, 0x00,
   0xa1, 0x48, 0x63, 0x9a, 0x16, 0x03, 0x03, 0x47, 0x15, 0x00, 0x93, 0x08,
   0x00, 0x08, 0x63, 0x74, 0x17, 0x03, 0x83, 0x46, 0x25, 0x00, 0xc9, 0x42,
   0x63, 0x9f, 0x56, 0x00, 0x83, 0x47, 0x35, 0x00, 0x63, 0xfb, 0x17, 0x01,
   0xf1, 0x15, 0x63, 0x98, 0xf5, 0x00, 0x18, 0xe2, 0x23, 0x34, 0x06, 0x01,
   0x1c, 0xea, 0x01, 0x45, 0x82, 0x80, 0x09, 0x45, 0x82, 0x80, 0x13, 0x00]

def bodyLength : Nat := 70

def image : List UInt8 := fetchBytes.map UInt8.ofBitVec

def sites : List Nat := [0, 2, 4, 8, 12, 14, 18, 22, 26, 30, 34, 36, 40, 44, 48, 50, 54, 56, 60, 62, 64, 66, 68]

def halfword (offset : Nat) : BitVec 16 :=
  fetchBytes[offset + 1]! ++ fetchBytes[offset]!

abbrev r : BitVec 5 → regidx := .Regidx

def expandedAt : Nat → Option (Nat × instruction)
  | 0 => some (2, .LOAD (0, r 11, r 11, false, 8))
  | 2 => some (2, .ITYPE (4, r 0, r 16, .ADDI))
  | 4 => some (4, .BTYPE (62, r 16, r 11, .BLTU))
  | 8 => some (4, .LOAD (0, r 10, r 13, true, 1))
  | 12 => some (2, .ITYPE (8, r 0, r 17, .ADDI))
  | 14 => some (4, .BTYPE (52, r 17, r 13, .BNE))
  | 18 => some (4, .LOAD (1, r 10, r 14, true, 1))
  | 22 => some (4, .ITYPE (128, r 0, r 17, .ADDI))
  | 26 => some (4, .BTYPE (40, r 17, r 14, .BGEU))
  | 30 => some (4, .LOAD (2, r 10, r 13, true, 1))
  | 34 => some (2, .ITYPE (18, r 0, r 5, .ADDI))
  | 36 => some (4, .BTYPE (30, r 5, r 13, .BNE))
  | 40 => some (4, .LOAD (3, r 10, r 15, true, 1))
  | 44 => some (4, .BTYPE (22, r 17, r 15, .BGEU))
  | 48 => some (2, .ITYPE (-4, r 11, r 11, .ADDI))
  | 50 => some (4, .BTYPE (16, r 15, r 11, .BNE))
  | 54 => some (2, .STORE (0, r 14, r 12, 8))
  | 56 => some (4, .STORE (8, r 16, r 12, 8))
  | 60 => some (2, .STORE (16, r 15, r 12, 8))
  | 62 => some (2, .ITYPE (0, r 0, r 10, .ADDI))
  | 64 => some (2, .JALR (0, r 1, r 0))
  | 66 => some (2, .ITYPE (2, r 0, r 10, .ADDI))
  | 68 => some (2, .JALR (0, r 1, r 0))
  | _ => none

def expand (inst : instruction) : instruction :=
  let result := match inst with
    | .C_LD (imm, src, dst) => execute_C_LD imm src dst
    | .C_SD (imm, src, dst) => execute_C_SD imm src dst
    | .C_LI (imm, dst) => execute_C_LI imm dst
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

end Quic.PbKey.RISCV64
