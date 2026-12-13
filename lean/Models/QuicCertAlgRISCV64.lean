import Models.RISCV64WordRAM
import Expected.QuicCertAlgBaseline

noncomputable section
namespace Quic.CertAlg.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def fetchBytes : List (BitVec 8) :=
  [0x83, 0xb2, 0x05, 0x00, 0x93, 0x06, 0x00, 0x00, 0x13, 0x03, 0xa0, 0x00,
   0x63, 0x9e, 0x62, 0x02, 0x83, 0x33, 0x05, 0x00, 0x37, 0xa3, 0x7b, 0x08,
   0x13, 0x03, 0x13, 0xc9, 0x13, 0x13, 0xe3, 0x00, 0x13, 0x03, 0x53, 0x31,
   0x13, 0x13, 0x03, 0x01, 0x13, 0x03, 0x33, 0x40, 0x13, 0x13, 0x13, 0x00,
   0x63, 0x90, 0x63, 0x04, 0x83, 0x53, 0x85, 0x00, 0x13, 0x03, 0x30, 0x20,
   0x63, 0x9a, 0x63, 0x02, 0x93, 0x06, 0x10, 0x00, 0x6f, 0x00, 0xc0, 0x02,
   0x13, 0x03, 0x50, 0x00, 0x63, 0x92, 0x62, 0x02, 0x83, 0x63, 0x05, 0x00,
   0x37, 0x03, 0x2b, 0x65, 0x13, 0x03, 0x63, 0x30, 0x63, 0x9a, 0x63, 0x00,
   0x83, 0x43, 0x45, 0x00, 0x13, 0x03, 0x00, 0x07, 0x63, 0x94, 0x63, 0x00,
   0x93, 0x06, 0x20, 0x00, 0x23, 0x30, 0xd6, 0x00, 0x13, 0x05, 0x00, 0x00,
   0x67, 0x80, 0x00, 0x00]

def bodyLength : Nat := 124

def image : List UInt8 := fetchBytes.map UInt8.ofBitVec

def sites : List Nat := [0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 60, 64, 68, 72, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120]

def halfword (offset : Nat) : BitVec 16 :=
  fetchBytes[offset + 1]! ++ fetchBytes[offset]!

abbrev r : BitVec 5 → regidx := .Regidx

def expandedAt : Nat → Option (Nat × instruction)
  | 0 => some (4, .LOAD (0, r 11, r 5, false, 8))
  | 4 => some (4, .ITYPE (0, r 0, r 13, .ADDI))
  | 8 => some (4, .ITYPE (10, r 0, r 6, .ADDI))
  | 12 => some (4, .BTYPE (60, r 6, r 5, .BNE))
  | 16 => some (4, .LOAD (0, r 10, r 7, false, 8))
  | 20 => some (4, .UTYPE (34746, r 6, .LUI))
  | 24 => some (4, .ITYPE ((-879), r 6, r 6, .ADDI))
  | 28 => some (4, .SHIFTIOP (14, r 6, r 6, .SLLI))
  | 32 => some (4, .ITYPE (789, r 6, r 6, .ADDI))
  | 36 => some (4, .SHIFTIOP (16, r 6, r 6, .SLLI))
  | 40 => some (4, .ITYPE (1027, r 6, r 6, .ADDI))
  | 44 => some (4, .SHIFTIOP (1, r 6, r 6, .SLLI))
  | 48 => some (4, .BTYPE (64, r 6, r 7, .BNE))
  | 52 => some (4, .LOAD (8, r 10, r 7, true, 2))
  | 56 => some (4, .ITYPE (515, r 0, r 6, .ADDI))
  | 60 => some (4, .BTYPE (52, r 6, r 7, .BNE))
  | 64 => some (4, .ITYPE (1, r 0, r 13, .ADDI))
  | 68 => some (4, .JAL (44, r 0))
  | 72 => some (4, .ITYPE (5, r 0, r 6, .ADDI))
  | 76 => some (4, .BTYPE (36, r 6, r 5, .BNE))
  | 80 => some (4, .LOAD (0, r 10, r 7, true, 4))
  | 84 => some (4, .UTYPE (414384, r 6, .LUI))
  | 88 => some (4, .ITYPE (774, r 6, r 6, .ADDI))
  | 92 => some (4, .BTYPE (20, r 6, r 7, .BNE))
  | 96 => some (4, .LOAD (4, r 10, r 7, true, 1))
  | 100 => some (4, .ITYPE (112, r 0, r 6, .ADDI))
  | 104 => some (4, .BTYPE (8, r 6, r 7, .BNE))
  | 108 => some (4, .ITYPE (2, r 0, r 13, .ADDI))
  | 112 => some (4, .STORE (0, r 13, r 12, 8))
  | 116 => some (4, .ITYPE (0, r 0, r 10, .ADDI))
  | 120 => some (4, .JALR (0, r 1, r 0))
  | _ => none

def decodeAt (offset : Nat) : SailM (Nat × instruction) := do
  let low := halfword offset
  return (4, ← encdec_backwards (halfword (offset + 2) ++ low))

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

end Quic.CertAlg.RISCV64
