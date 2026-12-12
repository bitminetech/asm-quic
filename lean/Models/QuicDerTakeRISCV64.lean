import Models.RISCV64WordRAM
import Expected.QuicDerTakeBaseline

noncomputable section
namespace Quic.DerTake.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def fetchBytes : List (BitVec 8) :=
  [0x13, 0x83, 0x06, 0x00, 0x83, 0x36, 0x06, 0x00, 0x13, 0x06, 0x03, 0x00,
   0x93, 0x08, 0x20, 0x00, 0x63, 0xec, 0x16, 0x09, 0x03, 0x47, 0x05, 0x00,
   0x63, 0x08, 0x07, 0x08, 0x93, 0x78, 0xf7, 0x01, 0x13, 0x08, 0xf0, 0x01,
   0x63, 0x82, 0x08, 0x09, 0x83, 0xb2, 0x05, 0x00, 0x63, 0x1e, 0x57, 0x06,
   0x83, 0x47, 0x15, 0x00, 0x13, 0x08, 0x20, 0x00, 0x93, 0x08, 0x00, 0x08,
   0x63, 0xe8, 0x17, 0x05, 0x93, 0x08, 0x10, 0x08, 0x63, 0x88, 0x17, 0x03,
   0x93, 0x08, 0x20, 0x08, 0x63, 0x9e, 0x17, 0x05, 0x93, 0x08, 0x40, 0x00,
   0x63, 0xea, 0x16, 0x05, 0x83, 0x47, 0x25, 0x00, 0x63, 0x86, 0x07, 0x04,
   0x83, 0x48, 0x35, 0x00, 0x93, 0x97, 0x87, 0x00, 0xb3, 0xe7, 0x17, 0x01,
   0x13, 0x08, 0x40, 0x00, 0x6f, 0x00, 0xc0, 0x01, 0x93, 0x08, 0x30, 0x00,
   0x63, 0xe8, 0x16, 0x03, 0x83, 0x47, 0x25, 0x00, 0x93, 0x08, 0x00, 0x08,
   0x63, 0xe2, 0x17, 0x03, 0x13, 0x08, 0x30, 0x00, 0xb3, 0x08, 0xf8, 0x00,
   0x63, 0xec, 0x16, 0x01, 0x23, 0x30, 0xe6, 0x00, 0x23, 0x34, 0x06, 0x01,
   0x23, 0x38, 0x16, 0x01, 0x13, 0x05, 0x00, 0x00, 0x67, 0x80, 0x00, 0x00,
   0x13, 0x05, 0x20, 0x00, 0x67, 0x80, 0x00, 0x00]

def bodyLength : Nat := 176

def image : List UInt8 := fetchBytes.map UInt8.ofBitVec

def sites : List Nat := (List.range 44).map (4 * ·)

def halfword (offset : Nat) : BitVec 16 :=
  fetchBytes[offset + 1]! ++ fetchBytes[offset]!

abbrev r : BitVec 5 → regidx := .Regidx

def expandedAt : Nat → Option (Nat × instruction)
  | 0 => some (4, .ITYPE (0, r 13, r 6, .ADDI))
  | 4 => some (4, .LOAD (0, r 12, r 13, false, 8))
  | 8 => some (4, .ITYPE (0, r 6, r 12, .ADDI))
  | 12 => some (4, .ITYPE (2, r 0, r 17, .ADDI))
  | 16 => some (4, .BTYPE (152, r 17, r 13, .BLTU))
  | 20 => some (4, .LOAD (0, r 10, r 14, true, 1))
  | 24 => some (4, .BTYPE (144, r 0, r 14, .BEQ))
  | 28 => some (4, .ITYPE (31, r 14, r 17, .ANDI))
  | 32 => some (4, .ITYPE (31, r 0, r 16, .ADDI))
  | 36 => some (4, .BTYPE (132, r 16, r 17, .BEQ))
  | 40 => some (4, .LOAD (0, r 11, r 5, false, 8))
  | 44 => some (4, .BTYPE (124, r 5, r 14, .BNE))
  | 48 => some (4, .LOAD (1, r 10, r 15, true, 1))
  | 52 => some (4, .ITYPE (2, r 0, r 16, .ADDI))
  | 56 => some (4, .ITYPE (128, r 0, r 17, .ADDI))
  | 60 => some (4, .BTYPE (80, r 17, r 15, .BLTU))
  | 64 => some (4, .ITYPE (129, r 0, r 17, .ADDI))
  | 68 => some (4, .BTYPE (48, r 17, r 15, .BEQ))
  | 72 => some (4, .ITYPE (130, r 0, r 17, .ADDI))
  | 76 => some (4, .BTYPE (92, r 17, r 15, .BNE))
  | 80 => some (4, .ITYPE (4, r 0, r 17, .ADDI))
  | 84 => some (4, .BTYPE (84, r 17, r 13, .BLTU))
  | 88 => some (4, .LOAD (2, r 10, r 15, true, 1))
  | 92 => some (4, .BTYPE (76, r 0, r 15, .BEQ))
  | 96 => some (4, .LOAD (3, r 10, r 17, true, 1))
  | 100 => some (4, .SHIFTIOP (8, r 15, r 15, .SLLI))
  | 104 => some (4, .RTYPE (r 17, r 15, r 15, .OR))
  | 108 => some (4, .ITYPE (4, r 0, r 16, .ADDI))
  | 112 => some (4, .JAL (28, r 0))
  | 116 => some (4, .ITYPE (3, r 0, r 17, .ADDI))
  | 120 => some (4, .BTYPE (48, r 17, r 13, .BLTU))
  | 124 => some (4, .LOAD (2, r 10, r 15, true, 1))
  | 128 => some (4, .ITYPE (128, r 0, r 17, .ADDI))
  | 132 => some (4, .BTYPE (36, r 17, r 15, .BLTU))
  | 136 => some (4, .ITYPE (3, r 0, r 16, .ADDI))
  | 140 => some (4, .RTYPE (r 15, r 16, r 17, .ADD))
  | 144 => some (4, .BTYPE (24, r 17, r 13, .BLTU))
  | 148 => some (4, .STORE (0, r 14, r 12, 8))
  | 152 => some (4, .STORE (8, r 16, r 12, 8))
  | 156 => some (4, .STORE (16, r 17, r 12, 8))
  | 160 => some (4, .ITYPE (0, r 0, r 10, .ADDI))
  | 164 => some (4, .JALR (0, r 1, r 0))
  | 168 => some (4, .ITYPE (2, r 0, r 10, .ADDI))
  | 172 => some (4, .JALR (0, r 1, r 0))
  | _ => none

def decodeAt (offset : Nat) : SailM (Nat × instruction) := do
  return (4, ← encdec_backwards (halfword (offset + 2) ++ halfword offset))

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
  | .F_Base word => return some (4, ← encdec_backwards word)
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

end Quic.DerTake.RISCV64
