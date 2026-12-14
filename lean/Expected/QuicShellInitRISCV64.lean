import Expected.QuicShellSockaddrRISCV64
import Models.RISCV64WordRAM
import Expected.QuicShellInitContract

noncomputable section
namespace Quic.ShellInit.RISCV64

open Quic.ShellSockaddr (Address TraceEvent Within Span Apart OS)
open Quic.Put24.Contract (Profile Load)
open Quic.ShellInit.Registered

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM hiding Address

open Quic.RISCV64.WordRAM

def bytes : List UInt8 :=
  [0x59, 0x71, 0x06, 0xe0, 0x22, 0xe4, 0x26, 0xe8, 0x4a, 0xec, 0x4e, 0xf0,
   0x52, 0xf4, 0x56, 0xf8, 0x5a, 0xfc, 0xde, 0xe0, 0xe2, 0xe4, 0xe6, 0xe8,
   0xea, 0xec, 0xee, 0xf0, 0x83, 0x32, 0x05, 0x00, 0x13, 0x03, 0x00, 0x0b,
   0xaa, 0x85, 0x05, 0x45, 0x63, 0xe5, 0x62, 0x00, 0x23, 0xb4, 0x05, 0x00,
   0x01, 0x45, 0x82, 0x60, 0x22, 0x64, 0xc2, 0x64, 0x62, 0x69, 0x82, 0x79,
   0x22, 0x7a, 0xc2, 0x7a, 0x62, 0x7b, 0x86, 0x6b, 0x26, 0x6c, 0xc6, 0x6c,
   0x66, 0x6d, 0x86, 0x7d, 0x65, 0x61, 0x82, 0x80]

def offsets : List Nat :=
  [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26,
   28, 32, 36, 38, 40, 44, 48, 50, 52, 54, 56, 58, 60, 62,
   64, 66, 68, 70, 72, 74, 76, 78]

def executeScalar (instr : instruction) : SailM ExecutionResult :=
  match instr with
  | .ITYPE (imm, src, dst, op) => execute_ITYPE imm src dst op
  | .RTYPE (src2, src1, dst, op) => execute_RTYPE src2 src1 dst op
  | .LOAD (imm, src, dst, unsigned, width) => execute_LOAD imm src dst unsigned width
  | .STORE (imm, src, dst, width) => execute_STORE imm src dst width
  | .JAL (imm, dst) => execute_JAL imm dst
  | .JALR (imm, src, dst) => execute_JALR imm src dst
  | .BTYPE (imm, src2, src1, op) => execute_BTYPE imm src2 src1 op
  | _ => pure (.Illegal_Instruction ())

def expand (instr : instruction) : ExecutionResult :=
  match instr with
  | .C_ADDI16SP imm => execute_C_ADDI16SP imm
  | .C_ADDI4SPN (dst, imm) => execute_C_ADDI4SPN dst imm
  | .C_SDSP (offset, src) => execute_C_SDSP offset src
  | .C_LDSP (offset, dst) => execute_C_LDSP offset dst
  | .C_LI (imm, dst) => execute_C_LI imm dst
  | .C_MV (dst, src) => execute_C_MV dst src
  | .C_BNEZ (imm, src) => execute_C_BNEZ imm src
  | .C_JR src => execute_C_JR src
  | _ => .ExecuteAs instr

def executeSite (instr : instruction) : SailM ExecutionResult :=
  match expand instr with
  | .ExecuteAs scalar => executeScalar scalar
  | other => pure other

def halfword (offset : Nat) : BitVec 16 := bytes[offset + 1]!.toBitVec ++ bytes[offset]!.toBitVec

def highHalf (mapping : LinuxMapping) (base : Address) (offset : Nat) : BitVec 16 :=
  if offset + 4 ≤ bytes.length then halfword (offset + 2)
  else mappedBytes mapping (base + BitVec.ofNat 64 (offset+2)) 2

open Quic.ShellSockaddr.RISCV64 (read)

structure Context where
  entry : RAMMachine
  base : Address
  ctx : Address
  stack : Address
  target : Address
  mapping : LinuxMapping
  physicalCount : Address
  physicalStack : Address
  footprint : Nat → Prop

def stackBase (c : Context) := c.stack - 112

def mutableRegs : List Register := [.PC, .nextPC, .x2, .x5, .x6, .x10, .x11]

def Stable (c : Context) (s : RAMMachine) :=
  (∀ reg ∉ mutableRegs, s.regs.get? reg = c.entry.regs.get? reg) ∧
  ∀ i, c.footprint i → s.mem[i]? = c.entry.mem[i]?

def Holds (s : RAMMachine) (a v : Address) :=
  ∀ i : Nat, i < 8 → s.mem[(a + BitVec.ofNat 64 i).toNat]? =
    some ((v >>> (8 * i)).setWidth 8)

structure ReadGrant (s : RAMMachine) (p v : Address) : Prop where
  access : ∃ mapping, OrdinaryRead mapping s p 8 (.Load .Data) ∧ mappedBytes mapping p 8 = v
  unmasked : (transform_effective_address (.Virtaddr p) (.Load .Data)).run s = .ok (.Virtaddr p) s
  mstatus : ∃ bits : Address, s.regs.get? .mstatus = some bits ∧ _get_Mstatus_MPRV bits = 0#1
  mode : ∃ mode, (translationMode .User).run s = .ok mode s

def savedRegs : List Register := [.x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23,
  .x24, .x25, .x26, .x27]

structure Entry (c : Context) (extent : Nat) : Prop where
  geometry : Region c.ctx extent c.base bytes.length (stackBase c) 112
  space : 112 ≤ c.stack.toNat
  size : (mappedBytes c.mapping c.ctx 8).toNat = extent
  pc : c.entry.regs.get? .PC = some c.base
  ctx : c.entry.regs.get? .x10 = some c.ctx
  sp : c.entry.regs.get? .x2 = some c.stack
  ra : c.entry.regs.get? .x1 = some c.target
  definedRegs : ∀ r ∈ savedRegs, ∃ v, c.entry.regs.get? r = some v
  stack : c.stack.toNat % 16 = 0
  returnAligned : Sail.BitVec.access c.target 0 = 0#1
  misa : c.entry.regs.get? .misa = some 0x800000000014112d#64
  supervisor : c.entry.regs.get? .senvcfg = some 0#64
  machine : c.entry.regs.get? .menvcfg = some 0#64
  privilege : c.entry.regs.get? .cur_privilege = some .User
  aligned : c.base.toNat % 4 = 0
  alignedCode : ∀ off ∈ offsets, Sail.BitVec.access (c.base + BitVec.ofNat 64 off) 0 = 0#1
  image : ∀ s, Stable c s → ∀ off ∈ offsets, InitialFetchGranules c.mapping s
    (c.base + BitVec.ofNat 64 off) (halfword off) (highHalf c.mapping c.base off)
  physicalFrame : Span c.physicalStack 112
  physicalOutput : required ≤ extent → Span c.physicalCount 8
  separated : required ≤ extent → Apart c.physicalCount 8 c.physicalStack 112
  stackSafe : ∀ p, Within c.physicalStack 112 p → ¬ c.footprint p.toNat
  countSafe : required ≤ extent → ∀ p, Within c.physicalCount 8 p → ¬ c.footprint p.toNat
  header : ∀ t, Stable c t → ReadGrant t c.ctx (mappedBytes c.mapping c.ctx 8)
  writeCount : required ≤ extent → ∀ t, Stable c t → OrdinaryWordWrite t (c.ctx + 8) c.physicalCount
  save : ∀ t, Stable c t → ∀ i : Nat, i + 8 ≤ 112 → i % 8 = 0 →
    OrdinaryWordWrite t (stackBase c + BitVec.ofNat 64 i) (c.physicalStack + BitVec.ofNat 64 i)
  restore : ∀ t, Stable c t → ∀ i : Nat, i + 8 ≤ 112 → i % 8 = 0 →
    ∀ v, Holds t (c.physicalStack + BitVec.ofNat 64 i) v →
      ReadGrant t (stackBase c + BitVec.ofNat 64 i) v

def observeAt (base : Address) (s : RAMMachine) : Option TraceEvent := do
  let pc ← s.regs.get? .PC
  let off := (pc-base).toNat
  if 2 ≤ off ∧ off < 28 then
    pure (pc, none, some ((← s.regs.get? .x2) + BitVec.ofNat 64 (4*(off-2)), 8))
  else if 50 ≤ off ∧ off < 76 then
    pure (pc, some ((← s.regs.get? .x2) + BitVec.ofNat 64 (4*(off-50)), 8), none)
  else if off = 28 then pure (pc, some ((← s.regs.get? .x10), 8), none)
  else if off = 44 then pure (pc, none, some ((← s.regs.get? .x11) + 8, 8))
  else pure (pc, none, none)

def NormalReturn (c : Context) (t : RAMMachine) : Prop :=
  t.regs.get? .PC = some c.target ∧ t.regs.get? .x2 = some c.stack ∧ Stable c t

inductive Fetched (base : Address) : RAMMachine → List TraceEvent → RAMMachine → Prop where
  | done (s : RAMMachine) : Fetched base s [] s
  | next {s t u : RAMMachine} {head : TraceEvent} {trace : List TraceEvent}
      (observation : observeAt base s = some head)
      (step : (retireFetched executeSite).run s = .ok true t)
      (tail : Fetched base t trace u) : Fetched base s (head :: trace) u


def plan (short : Bool) : List Site :=
  [⟨0, 4, .none⟩, ⟨2, 2, .saved true 0 8⟩, ⟨4, 4, .saved true 8 8⟩,
   ⟨6, 2, .saved true 16 8⟩, ⟨8, 4, .saved true 24 8⟩, ⟨10, 2, .saved true 32 8⟩,
   ⟨12, 4, .saved true 40 8⟩, ⟨14, 2, .saved true 48 8⟩, ⟨16, 4, .saved true 56 8⟩,
   ⟨18, 2, .saved true 64 8⟩, ⟨20, 4, .saved true 72 8⟩, ⟨22, 2, .saved true 80 8⟩,
   ⟨24, 4, .saved true 88 8⟩, ⟨26, 2, .saved true 96 8⟩, ⟨28, 4, .header⟩,
   ⟨32, 4, .none⟩, ⟨36, 4, .none⟩, ⟨38, 2, .none⟩,
   ⟨40, 4, .none⟩] ++
  (if short then [] else [⟨44, 4, .count⟩, ⟨48, 4, .none⟩]) ++
  [⟨50, 2, .saved false 0 8⟩, ⟨52, 4, .saved false 8 8⟩, ⟨54, 2, .saved false 16 8⟩,
   ⟨56, 4, .saved false 24 8⟩, ⟨58, 2, .saved false 32 8⟩, ⟨60, 4, .saved false 40 8⟩,
   ⟨62, 2, .saved false 48 8⟩, ⟨64, 4, .saved false 56 8⟩, ⟨66, 2, .saved false 64 8⟩,
   ⟨68, 4, .saved false 72 8⟩, ⟨70, 2, .saved false 80 8⟩, ⟨72, 4, .saved false 88 8⟩,
   ⟨74, 2, .saved false 96 8⟩, ⟨76, 4, .none⟩, ⟨78, 2, .none⟩]


end Quic.ShellInit.RISCV64
