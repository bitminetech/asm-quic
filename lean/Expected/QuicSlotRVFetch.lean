import Expected.QuicSlotRV

noncomputable section
namespace Quic.Slot.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract

def imageHalf (i : Nat) : BitVec 16 :=
  let image := Registered.image .linuxRV
  BitVec.append (image[i + 1]?.getD 0).toBitVec (image[i]?.getD 0).toBitVec

def siteAt (i : Fin decodedSites.length) := decodedSites[i.val]

def sitePC (base : Word) (i : Nat) : Word := base + BitVec.ofNat 64 i

structure FetchContext (mapping : LinuxMapping) (initial : RAMMachine) (base : Word)
    (footprint : Nat → Prop) (scope : Word → Nat → MemoryAccessType mem_payload → Prop) where
  platform : StableOrdinaryRAM initial mapping footprint scope
  misa : initial.regs.get? .misa = some 0x800000000014112d#64
  supervisor : initial.regs.get? .senvcfg = some 0#64
  machine : initial.regs.get? .menvcfg = some 0#64
  privilege : initial.regs.get? .cur_privilege = some .User
  atSites : ∀ i : Fin decodedSites.length,
    let off := (siteAt i).1
    let pc := sitePC base off
    Sail.BitVec.access pc 0 = 0#1 ∧
    scope pc 4 (.InstructionFetch ()) ∧ scope pc 2 (.InstructionFetch ()) ∧
    scope (pc + 2) 2 (.InstructionFetch ()) ∧
    InitialFetchGranules mapping initial pc (imageHalf off) (imageHalf (off + 2))

def FetchedAtExpected : Prop :=
  ∀ mapping initial base footprint scope,
    FetchContext mapping initial base footprint scope → ∀ s i,
    ProtectedFrame footprint initial s → s.regs.get? .PC = some (sitePC base (siteAt i).1) →
    (match (siteAt i).2.1 with
      | .short half => (fetch ()).run s = .ok (.F_RVC half) s
      | .long word => (fetch ()).run s = .ok (.F_Base word) s) ∧
    (decodeEncoding (siteAt i).2.1).run s = .ok (siteAt i).2.2 s

abbrev r : BitVec 5 → regidx := .Regidx

def expanded (reg : BitVec 3) : regidx := r (8 + reg.zeroExtend 5)

def executeSite : instruction → SailM ExecutionResult
  | .C_LD (0, .Cregidx src, .Cregidx dst) => execute_LOAD 0 (expanded src) (expanded dst) false 8
  | .C_SRLI (imm, .Cregidx dst) => execute_SHIFTIOP imm (expanded dst) (expanded dst) .SRLI
  | .C_ADD (dst, src) => execute_RTYPE src dst dst .ADD
  | .C_LI (imm, dst) => execute_ITYPE (imm.signExtend 12) (r 0) dst .ADDI
  | .C_JR src => execute_JALR 0 src (r 0)
  | .LOAD (imm, src, dst, unsigned, width) => execute_LOAD imm src dst unsigned width
  | .STORE (imm, src, dst, width) => execute_STORE imm src dst width
  | .SHIFTIOP (imm, src, dst, operation) => execute_SHIFTIOP imm src dst operation
  | .BTYPE (imm, src₂, src₁, operation) => execute_BTYPE imm src₂ src₁ operation
  | .RTYPE (src₂, src₁, dst, operation) => execute_RTYPE src₂ src₁ dst operation
  | .ITYPE (imm, src, dst, operation) => execute_ITYPE imm src dst operation
  | .JALR (imm, src, dst) => execute_JALR imm src dst
  | .MUL (src₂, src₁, dst, operation) => execute_MUL src₂ src₁ dst operation
  | _ => pure (.Illegal_Instruction ())

def Encoding.width : Encoding → Word
  | .short _ => 2
  | .long _ => 4

/-- The Sail semantics supplies the base forms of these compressed instructions. -/
def expandedInstruction (i : instruction) : instruction :=
  let abbreviation := match i with
    | .C_LD (imm, src, dst) => some (execute_C_LD imm src dst)
    | .C_SRLI (imm, dst) => some (execute_C_SRLI imm dst)
    | .C_ADD (dst, src) => some (execute_C_ADD dst src)
    | .C_LI (imm, dst) => some (execute_C_LI imm dst)
    | .C_JR src => some (execute_C_JR src)
    | _ => none
  match abbreviation with
  | some (.ExecuteAs expanded) => expanded
  | _ => i

def DispatchExpected : Prop :=
  ∀ (i : Fin decodedSites.length) s,
    (executeSite (expandedInstruction (siteAt i).2.2)).run s = (executeSite (siteAt i).2.2).run s

def RetireExpected : Prop :=
  ∀ mapping initial base footprint scope,
    FetchContext mapping initial base footprint scope → ∀ s i after next,
    ProtectedFrame footprint initial s → s.regs.get? .PC = some (sitePC base (siteAt i).1) →
    (executeSite (siteAt i).2.2).run
      (put s .nextPC (sitePC base (siteAt i).1 + (siteAt i).2.1.width)) = .ok (.Retire_Success ()) after →
    after.regs.get? .nextPC = some next →
    (retireFetched executeSite).run s = .ok true (put after .PC next)

end Quic.Slot.RISCV64
