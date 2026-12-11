import Expected.QuicEqualRISCV64Fetch
import LeanRV64D.InstsEnd

noncomputable section
namespace Quic.Equal.RISCV64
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
    (vmem_read (.Regidx 12) 0 8 (.Load .Data) false false false).run staged = .ok (.Ok word) staged →
    (wX_bits (.Regidx 12) word).run staged = .ok () loaded →
    loaded.regs.get? .nextPC = some (pc + 2#64) →
    fetchedStep.run s = .ok true (put loaded .PC (pc + 2#64))

inductive InputSite : Nat → regidx → regidx → Prop
  | first : InputSite 6 (.Regidx 10) (.Regidx 15)
  | second : InputSite 10 (.Regidx 11) (.Regidx 16)

def ByteLoadExpected : Prop :=
  ∀ (mapping : LinuxMapping) (s : RAMMachine) (pc : Address) (byte : BitVec 8)
    (loaded : RAMMachine) (off : Nat) (src dst : regidx), InputSite off src dst →
    s.regs.get? .PC = some pc →
    Sail.BitVec.access pc 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
    InitialFetchGranules mapping s pc (halfword off) (halfword (off + 2)) →
    let staged := put s .nextPC (pc + 4#64)
    (vmem_read src 0 1 (.Load .Data) false false false).run staged = .ok (.Ok byte) staged →
    (wX_bits dst (byte.zeroExtend 64)).run staged = .ok () loaded →
    loaded.regs.get? .nextPC = some (pc + 4#64) →
    fetchedStep.run s = .ok true (put loaded .PC (pc + 4#64))

def WordStoreExpected : Prop :=
  ∀ (mapping : LinuxMapping) (s : RAMMachine) (pc word : Address) (stored : RAMMachine),
    s.regs.get? .PC = some pc →
    Sail.BitVec.access pc 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
    InitialFetchGranules mapping s pc (halfword 32) (halfword 34) →
    let staged := put s .nextPC (pc + 2#64)
    (rX_bits (.Regidx 14)).run staged = .ok word staged →
    (vmem_write (.Regidx 13) 0 8 word (.Store .Data) false false false).run staged = .ok (.Ok true) stored →
    stored.regs.get? .nextPC = some (pc + 2#64) →
    fetchedStep.run s = .ok true (put stored .PC (pc + 2#64))

def ReturnExpected : Prop :=
  ∀ (mapping : LinuxMapping) (s : RAMMachine) (pc target : Address),
    s.regs.get? .PC = some pc →
    s.regs.get? .x1 = some target →
    Sail.BitVec.access pc 0 = 0#1 → Sail.BitVec.access target 0 = 0#1 →
    s.regs.get? .misa = some 0x800000000014112d#64 →
    s.regs.get? .senvcfg = some 0#64 → s.regs.get? .menvcfg = some 0#64 →
    s.regs.get? .cur_privilege = some .User →
    InitialFetchGranules mapping s pc (halfword 42) (halfword 44) →
    fetchedStep.run s = .ok true (put (put s .nextPC target) .PC target)

inductive AdvanceSite : Nat → Register → Address → Prop
  | first : AdvanceSite 20 .x10 1
  | second : AdvanceSite 22 .x11 1
  | count : AdvanceSite 24 .x12 (-1)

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
    offset = 26 → delta = -22 →
    Live mapping s pc offset →
    Sail.BitVec.access (pc + delta) 0 = 0#1 →
    fetchedStep.run s = .ok true (put (put s .nextPC (pc + delta)) .PC (pc + delta))

inductive ClearSite : Nat → Register → Prop
  | setup : ClearSite 2 .x14
  | status : ClearSite 34 .x10
  | acc : ClearSite 36 .x14
  | first : ClearSite 38 .x15
  | second : ClearSite 40 .x16

def ClearExpected : Prop :=
  ∀ (mapping : LinuxMapping) (s : RAMMachine) (pc : Address) (off : Nat)
    (reg : Register) (isGPR : RegisterType reg = Address),
    ClearSite off reg → Live mapping s pc off →
    let next := pc + 2#64
    fetchedStep.run s = .ok true (put (put (put s .nextPC next) reg (isGPR.symm ▸ 0)) .PC next)

def XorExpected : Prop :=
  ∀ (mapping : LinuxMapping) (s : RAMMachine) (pc a b : Address),
    Live mapping s pc 14 → s.regs.get? .x15 = some a → s.regs.get? .x16 = some b →
    let next := pc + 4#64
    fetchedStep.run s = .ok true (put (put (put s .nextPC next) .x15 (a ^^^ b)) .PC next)

def OrExpected : Prop :=
  ∀ (mapping : LinuxMapping) (s : RAMMachine) (pc acc diff : Address),
    Live mapping s pc 18 → s.regs.get? .x14 = some acc → s.regs.get? .x15 = some diff →
    let next := pc + 2#64
    fetchedStep.run s = .ok true (put (put (put s .nextPC next) .x14 (acc ||| diff)) .PC next)

def CompareExpected : Prop :=
  ∀ (mapping : LinuxMapping) (s : RAMMachine) (pc acc : Address),
    Live mapping s pc 28 → s.regs.get? .x14 = some acc →
    let next := pc + 4#64
    fetchedStep.run s =
      .ok true (put (put (put s .nextPC next) .x14 (if acc = 0 then 1 else 0)) .PC next)

def branchResult (s : RAMMachine) (pc : Address) (width : Nat) (offset : Address) (taken : Bool) :
    RAMMachine :=
  let next := if taken then pc + offset else pc + BitVec.ofNat 64 width
  put (put s .nextPC next) .PC next

def BranchExpected : Prop :=
  ∀ (mapping : LinuxMapping) (s : RAMMachine) (pc count : Address),
    Live mapping s pc 4 → s.regs.get? .x12 = some count →
    Sail.BitVec.access (pc + 24#64) 0 = 0#1 →
    fetchedStep.run s = .ok true (branchResult s pc 2 24 (count == 0))

end Quic.Equal.RISCV64
