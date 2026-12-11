import Expected.QuicCopyRISCV64Fetch
import LeanRV64D.InstsEnd

noncomputable section
namespace Quic.Copy.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def scalar : instruction → SailM ExecutionResult
  | .LOAD (imm, src, dst, unsigned, width) => execute_LOAD imm src dst unsigned width
  | .STORE (imm, src, dst, width) => execute_STORE imm src dst width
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

end Quic.Copy.RISCV64
