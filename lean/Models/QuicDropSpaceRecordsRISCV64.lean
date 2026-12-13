import Models.QuicDropSpaceRecordsLinked
import Models.RISCV64WordRAM

noncomputable section

namespace Quic.DropSpaceRecords.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

def halfword (image : Linked.Image) (offset : Nat) : BitVec 16 :=
  let bytes := image.bytes ++ image.fetchSuffix
  bytes[offset + 1]!.toBitVec ++ bytes[offset]!.toBitVec

/-- RV64GC decodes at halfword boundaries. Bytes after the symbol extent may
be fetched, but cannot be a retirement site. -/
def startsFrom (image : Linked.Image) (offset : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => if offset < image.bytes.length then
      offset :: startsFrom image (offset + if isRVC (halfword image offset) then 2 else 4) n
    else []

def starts (image : Linked.Image) : List Nat := startsFrom image 0 image.bytes.length

def address (base : Address) (offset : Nat) : Address := base + BitVec.ofNat 64 offset

def sites : List Address :=
  (Linked.images .linuxRV).flatMap fun image => (starts image).map (address (BitVec.ofNat 64 image.entry))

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

def fetchDecode : SailM (Option (Nat × instruction)) := do
  match ← fetch () with
  | .F_Base word => return some (4, ← encdec_backwards word)
  | .F_RVC word => return some (2, expand (← encdec_compressed_backwards word))
  | _ => return none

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

structure Access where
  pc : Address
  fetchWidth : Nat
  read : Option (Address × Nat)
  write : Option (Address × Nat)
  deriving DecidableEq

def observe (width : Nat) (i : instruction) : SailM Access := do
  let pc ← get_arch_pc ()
  let granule := if pc.toNat % 4 = 0 then 4 else width
  match i with
  | .LOAD (imm, src, _, _, n) =>
    let ptr ← rX_bits src
    return ⟨pc, granule, some (ptr + sign_extend (m := 64) imm, n), none⟩
  | .STORE (imm, _, src, n) =>
    let ptr ← rX_bits src
    return ⟨pc, granule, none, some (ptr + sign_extend (m := 64) imm, n)⟩
  | _ => return ⟨pc, granule, none, none⟩

def fetchedStep : SailM (Option Access) := do
  match ← fetchDecode with
  | some (width, i) =>
    let event ← observe width i
    if ← retireDecoded scalar width i then return some event else return none
  | none => return none

inductive Fetched (continuation : Address) : RAMMachine → List Access → RAMMachine → Prop where
  | done (s : RAMMachine) (ret : s.regs.get? .PC = some continuation) :
      Fetched continuation s [] s
  | next {s u t : RAMMachine} {event : Access} {events : List Access}
      (pc : s.regs.get? .PC = some event.pc) (inImage : event.pc ∈ sites)
      (running : event.pc ≠ continuation)
      (execute : fetchedStep.run s = .ok (some event) u)
      (tail : Fetched continuation u events t) :
      Fetched continuation s (event :: events) t

end Quic.DropSpaceRecords.RISCV64
