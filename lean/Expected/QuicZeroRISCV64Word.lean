import Expected.QuicZeroRISCV64Fetch
import LeanRV64D.InstsEnd

noncomputable section
namespace Quic.Zero.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def scalar : instruction → SailM ExecutionResult
  | .LOAD (imm, src, dst, unsigned, width) => execute_LOAD imm src dst unsigned width
  | .STORE (imm, src, dst, width) => execute_STORE imm src dst width
  | .RTYPE (rhs, lhs, dst, op) => execute_RTYPE rhs lhs dst op
  | .BTYPE (offset, rhs, lhs, op) => execute_BTYPE offset rhs lhs op
  | .ITYPE (imm, src, dst, op) => execute_ITYPE imm src dst op
  | .JAL (offset, dst) => execute_JAL offset dst
  | .JALR (offset, src, dst) => execute_JALR offset src dst
  | _ => pure (.Illegal_Instruction ())

def fetchedStep : SailM Bool := do
  match ← fetchDecode with
  | some (width, inst) => retireDecoded scalar width inst
  | none => return false

def WordLoadExpected : Prop :=
  ∀ (mapping : LinuxMapping) (s : RAMMachine) (pc : Address) (word : Address) (loaded : RAMMachine),
    s.regs.get? .PC = some pc →
    Sail.BitVec.access pc 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
    InitialFetchGranules mapping s pc (halfword 0) (halfword 2) →
    let staged := put s .nextPC (pc + 2#64)
    (vmem_read (.Regidx 11) 0 8 (.Load .Data) false false false).run staged = .ok (.Ok word) staged →
    (wX_bits (.Regidx 11) word).run staged = .ok () loaded →
    loaded.regs.get? .nextPC = some (pc + 2#64) →
    fetchedStep.run s = .ok true (put loaded .PC (pc + 2#64))

def WordStoreExpected : Prop :=
  ∀ (mapping : LinuxMapping) (s : RAMMachine) (pc : Address) (stored : RAMMachine),
    s.regs.get? .PC = some pc →
    Sail.BitVec.access pc 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
    InitialFetchGranules mapping s pc (halfword 8) (halfword 10) →
    let staged := put s .nextPC (pc + 4#64)
    (vmem_write (.Regidx 10) 0 8 0 (.Store .Data) false false false).run staged = .ok (.Ok true) stored →
    stored.regs.get? .nextPC = some (pc + 4#64) →
    fetchedStep.run s = .ok true (put stored .PC (pc + 4#64))

def ByteStoreExpected : Prop :=
  ∀ (mapping : LinuxMapping) (s : RAMMachine) (pc : Address) (stored : RAMMachine),
    s.regs.get? .PC = some pc →
    Sail.BitVec.access pc 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
    InitialFetchGranules mapping s pc (halfword 20) (halfword 22) →
    let staged := put s .nextPC (pc + 4#64)
    (vmem_write (.Regidx 10) 0 1 0 (.Store .Data) false false false).run staged = .ok (.Ok true) stored →
    stored.regs.get? .nextPC = some (pc + 4#64) →
    fetchedStep.run s = .ok true (put stored .PC (pc + 4#64))

def ReturnExpected : Prop :=
  ∀ (mapping : LinuxMapping) (s : RAMMachine) (pc target : Address),
    s.regs.get? .PC = some pc →
    s.regs.get? .x1 = some target →
    Sail.BitVec.access pc 0 = 0#1 → Sail.BitVec.access target 0 = 0#1 →
    s.regs.get? .misa = some 0x800000000014112d#64 →
    s.regs.get? .senvcfg = some 0#64 → s.regs.get? .menvcfg = some 0#64 →
    s.regs.get? .cur_privilege = some .User →
    InitialFetchGranules mapping s pc (halfword 32) (halfword 34) →
    fetchedStep.run s = .ok true (put (put s .nextPC target) .PC target)

inductive AdvanceSite : Nat → Register → Address → Prop
  | dstWord : AdvanceSite 12 .x10 8
  | countWord : AdvanceSite 14 .x11 (-8)
  | dstByte : AdvanceSite 24 .x10 1
  | countByte : AdvanceSite 26 .x11 (-1)

def AdvanceExpected : Prop :=
  ∀ (mapping : LinuxMapping) (s : RAMMachine) (pc value addend : Address)
    (offset : Nat) (reg : Register) (isGPR : RegisterType reg = Address),
    AdvanceSite offset reg addend →
    s.regs.get? .PC = some pc →
    s.regs.get? reg = some (isGPR.symm ▸ value) →
    Sail.BitVec.access pc 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
    InitialFetchGranules mapping s pc (halfword offset) (halfword (offset + 2)) →
    let next := pc + 2#64
    fetchedStep.run s =
      .ok true (put (put (put s .nextPC next) reg (isGPR.symm ▸ (value + addend))) .PC next)

def SuccessExpected : Prop :=
  ∀ (mapping : LinuxMapping) (s : RAMMachine) (pc : Address),
    s.regs.get? .PC = some pc →
    Sail.BitVec.access pc 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
    InitialFetchGranules mapping s pc (halfword 30) (halfword 32) →
    let next := pc + 2#64
    fetchedStep.run s = .ok true (put (put (put s .nextPC next) .x10 0) .PC next)

structure Live (mapping : LinuxMapping) (s : RAMMachine) (pc : Address) (offset : Nat) : Prop where
  atPC : s.regs.get? .PC = some pc
  aligned : Sail.BitVec.access pc 0 = 0#1
  misa : s.regs.get? .misa = some 0x800000000014112d#64
  supervisor : s.regs.get? .senvcfg = some 0#64
  machine : s.regs.get? .menvcfg = some 0#64
  user : s.regs.get? .cur_privilege = some .User
  image : InitialFetchGranules mapping s pc (halfword offset) (halfword (offset + 2))

def JumpExpected : Prop :=
  ∀ (mapping : LinuxMapping) (s : RAMMachine) (pc : Address) (offset : Nat) (delta : Address),
    (offset = 16 ∧ delta = -12 ∨ offset = 28 ∧ delta = -10) →
    Live mapping s pc offset →
    Sail.BitVec.access (pc + delta) 0 = 0#1 →
    fetchedStep.run s = .ok true (put (put s .nextPC (pc + delta)) .PC (pc + delta))

def SetupExpected : Prop :=
  ∀ (mapping : LinuxMapping) (s : RAMMachine) (pc : Address),
    Live mapping s pc 2 →
    fetchedStep.run s =
      .ok true (put (put (put s .nextPC (pc + 2#64)) .x13 8) .PC (pc + 2#64))

def branchResult (s : RAMMachine) (pc : Address) (width : Nat) (offset : Address) (taken : Bool) :
    RAMMachine :=
  let next := if taken then pc + offset else pc + BitVec.ofNat 64 width
  put (put s .nextPC next) .PC next

def BranchExpected : Prop :=
  (∀ (mapping : LinuxMapping) (s : RAMMachine) (pc count width : Address),
    Live mapping s pc 4 → s.regs.get? .x11 = some count → s.regs.get? .x13 = some width →
    Sail.BitVec.access (pc + 14#64) 0 = 0#1 →
    fetchedStep.run s = .ok true (branchResult s pc 4 14 (decide (count.toNat < width.toNat)))) ∧
  (∀ (mapping : LinuxMapping) (s : RAMMachine) (pc count : Address),
    Live mapping s pc 18 → s.regs.get? .x11 = some count →
    Sail.BitVec.access (pc + 12#64) 0 = 0#1 →
    fetchedStep.run s = .ok true (branchResult s pc 2 12 (count == 0)))

end Quic.Zero.RISCV64
