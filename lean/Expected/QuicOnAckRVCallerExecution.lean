import Expected.QuicOnAckRVCaller
import Models.RISCV64WordRAM

noncomputable section
namespace Quic.OnAck.RISCV64.Caller

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

structure Arguments where
  pc : Address
  target : Address
  state : Address
  connection : Address
  stack : Address
  space : Address
  count : Address
  clockNode : Address
  delay : Address
  ranges : Address
  physicalSlot : Nat → Address

def Arguments.request (a : Arguments) : Address := a.stack + 192#64

def gaps : Nat → Nat
  | 0 => 0 | 1 => 2 | 2 => 6 | 3 => 10 | 4 => 14 | 5 => 18
  | 6 => 22 | 7 => 26 | 8 => 28 | 9 => 30 | _ => 34

def bodyPC (a : Arguments) (i : Nat) : Address := a.pc + BitVec.ofNat 64 (gaps i)

def loadedHalves (link : Link) : Nat → BitVec 16 × BitVec 16
  | 0 => (0x018c, 0x82b3) | 1 => (0x82b3, 0x4194) | 2 => (0xb023, 0x0055)
  | 3 => (0xb423, 0x0145) | 4 => (0xb823, 0x0185) | 5 => (0x3283, 0x058d)
  | 6 => (0xbc23, 0x0055) | 7 => (0x8566, 0x8656) | 8 => (0x8656, 0xc0ef)
  | _ => (0xc0ef, (link.callWord >>> 16).setWidth 16)

def writePayload (a : Arguments) (i : Nat) (s : RAMMachine) : RAMMachine :=
  match i with
  | 0 => put s .x11 a.request
  | 1 => put s .x5 (a.connection - a.state)
  | 2 => patchWord s (a.physicalSlot 0) (a.connection - a.state)
  | 3 => patchWord s (a.physicalSlot 1) a.space
  | 4 => patchWord s (a.physicalSlot 2) a.count
  | 5 => put s .x5 a.delay
  | 6 => patchWord s (a.physicalSlot 3) a.delay
  | 7 => put s .x10 a.state
  | 8 => put s .x12 a.ranges
  | _ => put (put s .nextPC a.target) .x1 (bodyPC a 10)

def machineAt (a : Arguments) (s : RAMMachine) : Nat → RAMMachine
  | 0 => s
  | i + 1 =>
    let after := writePayload a i (put (machineAt a s i) .nextPC (bodyPC a (i + 1)))
    put after .PC (if i = 9 then a.target else bodyPC a (i + 1))

def stage (a : Arguments) (s : RAMMachine) (i : Nat) : RAMMachine :=
  put (machineAt a s i) .nextPC (bodyPC a (i + 1))

/-- Ordinary Linux virtual-memory read grants for the parser's decoded delay. -/
structure DelayRead (mapping : LinuxMapping) (s : RAMMachine) (a : Arguments) : Prop where
  ram : OrdinaryRead mapping s (a.clockNode + 88#64) 8 (.Load .Data)
  unm : (transform_effective_address (.Virtaddr (a.clockNode + 88#64)) (.Load .Data)).run s =
    .ok (.Virtaddr (a.clockNode + 88#64)) s
  aligned : (a.clockNode + 88#64).toNat % 8 = 0
  status : ∃ bits : Address, s.regs.get? .mstatus = some bits ∧ _get_Mstatus_MPRV bits = 0#1
  user : s.regs.get? .cur_privilege = some .User
  mode : ∃ mode, (translationMode .User).run s = .ok mode s

structure CallerGrants (mapping : LinuxMapping) (a : Arguments) (link : Link) (s : RAMMachine) : Prop where
  entry : s.regs.get? .PC = some a.pc
  stack : s.regs.get? .x2 = some a.stack
  connection : s.regs.get? .x9 = some a.connection
  space : s.regs.get? .x20 = some a.space
  ranges : s.regs.get? .x21 = some a.ranges
  count : s.regs.get? .x24 = some a.count
  state : s.regs.get? .x25 = some a.state
  clockNode : s.regs.get? .x26 = some a.clockNode
  write0 : OrdinaryWordWrite (stage a s 2) a.request (a.physicalSlot 0)
  write1 : OrdinaryWordWrite (stage a s 3) (a.request + 8#64) (a.physicalSlot 1)
  write2 : OrdinaryWordWrite (stage a s 4) (a.request + 16#64) (a.physicalSlot 2)
  write3 : OrdinaryWordWrite (stage a s 6) (a.request + 24#64) (a.physicalSlot 3)
  writeAligned : ∀ i : Fin 4, (a.request + BitVec.ofNat 64 (8 * i.val)).toNat % 8 = 0
  delayRead : DelayRead mapping (stage a s 5) a
  delayValue : mappedBytes mapping (a.clockNode + 88#64) 8 = a.delay
  pcAligned : ∀ i : Fin 10, Sail.BitVec.access (bodyPC a i.val) 0 = 0#1
  targetAligned : Sail.BitVec.access a.target 0 = 0#1
  placed : bodyPC a 9 + link.displacement.signExtend 64 = a.target
  image : ∀ i : Fin 10, InitialFetchGranules mapping (machineAt a s i.val) (bodyPC a i.val)
    (loadedHalves link i.val).1 (loadedHalves link i.val).2
  compressed : ∀ i : Fin 10,
    (currentlyEnabled .Ext_Zca).run (machineAt a s i.val) = .ok true (machineAt a s i.val)
  landing : ∀ i : Fin 10,
    (currentlyEnabled .Ext_Zicfilp).run (machineAt a s i.val) = .ok false (machineAt a s i.val)
  jumpCompressed : (currentlyEnabled .Ext_Zca).run (stage a s 9) = .ok true (stage a s 9)

def executeCaller (instr : instruction) : SailM ExecutionResult :=
  let expanded := match instr with
    | .C_ADDI4SPN v => some (execute_C_ADDI4SPN v.1 v.2)
    | .C_MV v => some (execute_C_MV v.1 v.2)
    | _ => none
  match expanded with
  | some (.ExecuteAs scalar) => executeScalar scalar
  | _ => executeScalar instr
where
  executeScalar : instruction → SailM ExecutionResult
    | .ITYPE (imm, rs, rd, .ADDI) => execute_ITYPE imm rs rd .ADDI
    | .RTYPE (rs2, rs1, rd, kind) => execute_RTYPE rs2 rs1 rd kind
    | .STORE (imm, rs, addr, 8) => execute_STORE imm rs addr 8
    | .LOAD (imm, addr, rd, false, 8) => execute_LOAD imm addr rd false 8
    | .JAL (imm, rd) => execute_JAL imm rd
    | _ => pure (.Illegal_Instruction ())

inductive Fetched : RAMMachine → List Address → RAMMachine → Prop where
  | done : Fetched s [] s
  | next (atPC : s.regs.get? .PC = some pc)
      (ran : (retireFetched executeCaller).run s = .ok true a)
      (tail : Fetched a trace t) : Fetched s (pc :: trace) t

def CallerExecutionExpected : Prop :=
  ∀ (mapping : LinuxMapping) (a : Arguments) (link : Link) (s : RAMMachine),
    CallerGrants mapping a link s →
    ∃ t, Fetched s ((List.range 10).map (bodyPC a)) t ∧
      t.regs.get? .PC = some a.target ∧ t.regs.get? .x1 = some (bodyPC a 10) ∧
      t.regs.get? .x2 = some a.stack ∧
      t.regs.get? .x10 = some a.state ∧ t.regs.get? .x11 = some a.request ∧
      t.regs.get? .x12 = some a.ranges ∧
      t.mem = (patchWord (patchWord (patchWord (patchWord s (a.physicalSlot 0)
        (a.connection - a.state)) (a.physicalSlot 1) a.space)
        (a.physicalSlot 2) a.count) (a.physicalSlot 3) a.delay).mem

end Quic.OnAck.RISCV64.Caller
