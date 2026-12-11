import Expected.QuicCopyRISCV64Fetch
import LeanRV64D.InstsEnd

noncomputable section
namespace Quic.Copy.RISCV64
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
  ∀ (mapping : LinuxMapping) (s : RAMMachine) (pc : Address) (offset : Nat)
    (src dst : regidx) (word : Address) (loaded : RAMMachine),
    (offset = 0 ∧ src = .Regidx 12 ∧ dst = .Regidx 12 ∨
      offset = 16 ∧ src = .Regidx 11 ∧ dst = .Regidx 15) →
    s.regs.get? .PC = some pc →
    Sail.BitVec.access pc 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
    InitialFetchGranules mapping s pc (halfword offset) (halfword (offset + 2)) →
    let staged := put s .nextPC (pc + 2#64)
    (vmem_read src 0 8 (.Load .Data) false false false).run staged = .ok (.Ok word) staged →
    (wX_bits dst word).run staged = .ok () loaded →
    loaded.regs.get? .nextPC = some (pc + 2#64) →
    fetchedStep.run s = .ok true (put loaded .PC (pc + 2#64))

def WordStoreExpected : Prop :=
  ∀ (mapping : LinuxMapping) (s : RAMMachine) (pc : Address) (word : Address) (stored : RAMMachine),
    s.regs.get? .PC = some pc →
    Sail.BitVec.access pc 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
    InitialFetchGranules mapping s pc (halfword 18) (halfword 20) →
    let staged := put s .nextPC (pc + 2#64)
    (rX_bits (.Regidx 15)).run staged = .ok word staged →
    (vmem_write (.Regidx 10) 0 8 word (.Store .Data) false false false).run staged = .ok (.Ok true) stored →
    stored.regs.get? .nextPC = some (pc + 2#64) →
    fetchedStep.run s = .ok true (put stored .PC (pc + 2#64))

def ByteStoreExpected : Prop :=
  ∀ (mapping : LinuxMapping) (s : RAMMachine) (pc : Address) (word : Address) (stored : RAMMachine),
    s.regs.get? .PC = some pc →
    Sail.BitVec.access pc 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
    InitialFetchGranules mapping s pc (halfword 34) (halfword 36) →
    let staged := put s .nextPC (pc + 4#64)
    (rX_bits (.Regidx 15)).run staged = .ok word staged →
    (vmem_write (.Regidx 10) 0 1 (word.truncate 8) (.Store .Data) false false false).run staged = .ok (.Ok true) stored →
    stored.regs.get? .nextPC = some (pc + 4#64) →
    fetchedStep.run s = .ok true (put stored .PC (pc + 4#64))

def ByteLoadExpected : Prop :=
  ∀ (mapping : LinuxMapping) (s : RAMMachine) (pc : Address) (byte : BitVec 8) (loaded : RAMMachine),
    s.regs.get? .PC = some pc →
    Sail.BitVec.access pc 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
    InitialFetchGranules mapping s pc (halfword 30) (halfword 32) →
    let staged := put s .nextPC (pc + 4#64)
    (vmem_read (.Regidx 11) 0 1 (.Load .Data) false false false).run staged = .ok (.Ok byte) staged →
    (wX_bits (.Regidx 15) (byte.zeroExtend 64)).run staged = .ok () loaded →
    loaded.regs.get? .nextPC = some (pc + 4#64) →
    fetchedStep.run s = .ok true (put loaded .PC (pc + 4#64))

def ReturnExpected : Prop :=
  ∀ (mapping : LinuxMapping) (s : RAMMachine) (pc target : Address),
    s.regs.get? .PC = some pc →
    s.regs.get? .x1 = some target →
    Sail.BitVec.access pc 0 = 0#1 → Sail.BitVec.access target 0 = 0#1 →
    s.regs.get? .misa = some 0x800000000014112d#64 →
    s.regs.get? .senvcfg = some 0#64 → s.regs.get? .menvcfg = some 0#64 →
    s.regs.get? .cur_privilege = some .User →
    InitialFetchGranules mapping s pc (halfword 48) (halfword 50) →
    fetchedStep.run s = .ok true (put (put s .nextPC target) .PC target)

inductive AdvanceSite : Nat → Register → Address → Prop
  | dstWord : AdvanceSite 20 .x10 8
  | srcWord : AdvanceSite 22 .x11 8
  | countWord : AdvanceSite 24 .x12 (-8)
  | dstByte : AdvanceSite 38 .x10 1
  | srcByte : AdvanceSite 40 .x11 1
  | countByte : AdvanceSite 42 .x12 (-1)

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
    InitialFetchGranules mapping s pc (halfword 46) (halfword 48) →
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
    (offset = 26 ∧ delta = -14 ∨ offset = 44 ∧ delta = -16) →
    Live mapping s pc offset →
    Sail.BitVec.access (pc + delta) 0 = 0#1 →
    fetchedStep.run s = .ok true (put (put s .nextPC (pc + delta)) .PC (pc + delta))

def SetupExpected : Prop :=
  (∀ (mapping : LinuxMapping) (s : RAMMachine) (pc a b : Address),
    Live mapping s pc 2 → s.regs.get? .x10 = some a → s.regs.get? .x11 = some b →
    fetchedStep.run s =
      .ok true (put (put (put s .nextPC (pc + 4#64)) .x13 (a ||| b)) .PC (pc + 4#64))) ∧
  (∀ (mapping : LinuxMapping) (s : RAMMachine) (pc a : Address),
    Live mapping s pc 6 → s.regs.get? .x13 = some a →
    fetchedStep.run s =
      .ok true (put (put (put s .nextPC (pc + 2#64)) .x13 (a &&& 7)) .PC (pc + 2#64))) ∧
  (∀ (mapping : LinuxMapping) (s : RAMMachine) (pc : Address),
    Live mapping s pc 10 →
    fetchedStep.run s =
      .ok true (put (put (put s .nextPC (pc + 2#64)) .x14 8) .PC (pc + 2#64)))

def branchResult (s : RAMMachine) (pc : Address) (width : Nat) (offset : Address) (taken : Bool) :
    RAMMachine :=
  let next := if taken then pc + offset else pc + BitVec.ofNat 64 width
  put (put s .nextPC next) .PC next

def BranchExpected : Prop :=
  (∀ (mapping : LinuxMapping) (s : RAMMachine) (pc alignment : Address),
    Live mapping s pc 8 → s.regs.get? .x13 = some alignment →
    Sail.BitVec.access (pc + 20#64) 0 = 0#1 →
    fetchedStep.run s = .ok true (branchResult s pc 2 20 (alignment != 0))) ∧
  (∀ (mapping : LinuxMapping) (s : RAMMachine) (pc count width : Address),
    Live mapping s pc 12 → s.regs.get? .x12 = some count → s.regs.get? .x14 = some width →
    Sail.BitVec.access (pc + 16#64) 0 = 0#1 →
    fetchedStep.run s = .ok true (branchResult s pc 4 16 (decide (count.toNat < width.toNat)))) ∧
  (∀ (mapping : LinuxMapping) (s : RAMMachine) (pc count : Address),
    Live mapping s pc 28 → s.regs.get? .x12 = some count →
    Sail.BitVec.access (pc + 18#64) 0 = 0#1 →
    fetchedStep.run s = .ok true (branchResult s pc 2 18 (count == 0)))

end Quic.Copy.RISCV64
