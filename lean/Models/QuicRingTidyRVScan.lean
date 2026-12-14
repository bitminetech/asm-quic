import Models.QuicRingTidyRVSuffix

noncomputable section
namespace Quic.RingTidy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def executeScan (i : instruction) : SailM ExecutionResult :=
  let expanded := match i with
    | .C_LD (imm, src, dst) => execute_C_LD imm src dst
    | .C_BEQZ (imm, src) => execute_C_BEQZ imm src
    | .C_BNEZ (imm, src) => execute_C_BNEZ imm src
    | .C_ADD (dst, src) => execute_C_ADD dst src
    | .C_SRLI (imm, dst) => execute_C_SRLI imm dst
    | .C_ANDI (imm, dst) => execute_C_ANDI imm dst
    | .C_ADDI (imm, dst) => execute_C_ADDI imm dst
    | .C_LI (imm, dst) => execute_C_LI imm dst
    | .C_J imm => execute_C_J imm
    | _ => .ExecuteAs i
  match expanded with
  | .ExecuteAs (.LOAD (imm, src, dst, unsigned, width)) => execute_LOAD imm src dst unsigned width
  | .ExecuteAs (.BTYPE (imm, rhs, lhs, op)) => execute_BTYPE imm rhs lhs op
  | .ExecuteAs (.RTYPE (rhs, lhs, dst, op)) => execute_RTYPE rhs lhs dst op
  | .ExecuteAs (.ITYPE (imm, src, dst, op)) => execute_ITYPE imm src dst op
  | .ExecuteAs (.SHIFTIOP (imm, src, dst, op)) => execute_SHIFTIOP imm src dst op
  | .ExecuteAs (.JAL (imm, dst)) => execute_JAL imm dst
  | _ => pure (.Illegal_Instruction ())

def scanPC (base : Address) (i : Nat) : Address := base + BitVec.ofNat 64 i

def ScanScratch (q : Register) : Prop :=
  q = .PC ∨ q = .nextPC ∨ q = .x13 ∨ q = .x14 ∨ q = .x15

def ScanFrame (initial s : RAMMachine) : Prop :=
  (∀ q, ¬ ScanScratch q → s.regs.get? q = initial.regs.get? q) ∧ s.mem = initial.mem

/-- Stable platform assumptions while the scan touches only its scratch registers. -/
structure ScanPlatform (mapping : LinuxMapping) (initial : RAMMachine)
    (base ring capacity : Address) : Prop where
  fetchAt : ∀ s : RAMMachine, ScanFrame initial s → ∀ i : Fin sites.length,
    (let address := scanPC base offsets[i.val]!
     s.regs.get? .PC = some address →
     InitialFetchGranules mapping s address sites[i.val].1.low (siteHigh i))
  pcAligned : ∀ i : Nat, i % 2 = 0 → Sail.BitVec.access (scanPC base i) 0 = 0#1
  compressed : ∀ s : RAMMachine, ScanFrame initial s →
    (currentlyEnabled .Ext_Zca).run s = .ok true s
  noLanding : ∀ s : RAMMachine, ScanFrame initial s →
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  loadAt : ∀ (s : RAMMachine) (address : Address), ScanFrame initial s →
    (∃ i : Nat, i < capacity.toNat ∧ address = ring + (BitVec.ofNat 64 i <<< 7)) →
    s.regs.get? .PC = some (scanPC base 14) →
    s.regs.get? .x15 = some address →
    OrdinaryRead mapping s (address + 16) 8 (.Load .Data) ∧
    (address + 16).toNat % 8 = 0 ∧
    (transform_effective_address (.Virtaddr (address + 16)) (.Load .Data)).run s =
      .ok (.Virtaddr (address + 16)) s ∧
    (∃ status : Address, s.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1) ∧
    s.regs.get? .cur_privilege = some .User ∧
    (∃ mode : SATPMode, (translationMode .User).run s = .ok mode s)

def scanStage (base : Address) (s : RAMMachine) (i width : Nat) : RAMMachine :=
  put s .nextPC (scanPC base (i + width))

def scanWrite (base : Address) (s : RAMMachine) (i width : Nat)
    (r : Register) (v : RegisterType r) : RAMMachine :=
  put (put (scanStage base s i width) r v) .PC (scanPC base (i + width))

def scanBranch (base : Address) (s : RAMMachine) (i width dest : Nat) (take : Bool) : RAMMachine :=
  let staged := scanStage base s i width
  put (if take then put staged .nextPC (scanPC base dest) else staged) .PC
    (scanPC base (if take then dest else i + width))

def scanRetire : Nat → SailM Bool
  | 0 => pure true
  | n + 1 => do
    let ok ← retireFetched executeScan
    if ok then scanRetire n else pure false

inductive ScanIteration where
  | failed
  | done (steps : Nat)
  | again (steps : Nat)

/-- Pure PC reads delimit the three possible exit branches in a scan iteration. -/
def scanIteration (base : Address) : SailM ScanIteration := do
  if !(← scanRetire 1) then return .failed
  if (← get_arch_pc ()) == scanPC base 34 then return .done 1
  if !(← scanRetire 6) then return .failed
  if (← get_arch_pc ()) == scanPC base 34 then return .done 7
  if !(← scanRetire 3) then return .failed
  if (← get_arch_pc ()) == scanPC base 6 then return .again 10
  if !(← scanRetire 2) then return .failed
  return .again 12

def scanLoop (base : Address) : Nat → SailM (Option Nat)
  | 0 => pure none
  | fuel + 1 => do
    match ← scanIteration base with
    | .failed => pure none
    | .done steps => pure (some steps)
    | .again steps => return (← scanLoop base fuel).map (steps + ·)

def mappedLive (mapping : LinuxMapping) (ring : Address) (head : Nat) : Bool :=
  let record := ring + (BitVec.ofNat 64 head <<< 7)
  ((mappedBytes mapping (record + 16) 8 >>> 24) &&& 1) != 0

end Quic.RingTidy.RISCV64
