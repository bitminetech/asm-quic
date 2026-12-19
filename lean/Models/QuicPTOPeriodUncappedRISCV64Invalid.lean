import Models.RISCV64StableRAM
import Requirements.QuicPTOPeriodUncapped

noncomputable section
namespace Quic.PTOPeriodUncapped.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def bytes : List UInt8 :=
  [0x8c, 0x61, 0x89, 0x46, 0x63, 0xee, 0xb6, 0x04, 0x93, 0x07, 0xf5, 0x7f,
   0x83, 0xb6, 0x97, 0x0e, 0x13, 0xd7, 0xe6, 0x03, 0x31, 0xe7, 0x8a, 0x06,
   0x13, 0x07, 0x80, 0x3e, 0x63, 0xf3, 0xe6, 0x00, 0xba, 0x86, 0x03, 0xb7,
   0x17, 0x0e, 0x33, 0x88, 0xe6, 0x00, 0x63, 0x6b, 0xd8, 0x02, 0x09, 0x47,
   0x63, 0x99, 0xe5, 0x00, 0x03, 0xb7, 0x17, 0x03, 0xb3, 0x06, 0xe8, 0x00,
   0x63, 0xe2, 0x06, 0x03, 0x36, 0x88, 0x03, 0xb7, 0x97, 0x0f, 0x93, 0x06,
   0x00, 0x04, 0x63, 0x7b, 0xd7, 0x00, 0xb3, 0x16, 0xe8, 0x00, 0x33, 0xd7,
   0xe6, 0x00, 0x63, 0x15, 0x07, 0x01, 0x14, 0xe2, 0x01, 0x45, 0x82, 0x80,
   0x09, 0x45, 0x82, 0x80]

def offsets : List Nat := [0, 2, 4, 96, 98]

private abbrev r : BitVec 5 → regidx := .Regidx
private def expanded (rs : BitVec 3) : regidx := r (rs.zeroExtend 5 + 8)

/-- Compressed operations use their standard expansions into base Sail handlers. -/
def executeSite : instruction → SailM ExecutionResult
  | .C_LD (imm, .Cregidx rs, .Cregidx rd) =>
      execute_LOAD (imm.zeroExtend 12 <<< 3) (expanded rs) (expanded rd) false 8
  | .C_LI (imm, rd) => execute_ITYPE (imm.signExtend 12) (r 0) rd .ADDI
  | .BTYPE (imm, r1, r2, op) => execute_BTYPE imm r1 r2 op
  | .C_JR rs => execute_JALR 0 rs (r 0)
  | _ => pure (.Illegal_Instruction ())

def relativeAddress (base : Address) (offset : Nat) : Address := base + BitVec.ofNat 64 offset

def halfword (offset : Nat) : BitVec 16 := bytes[offset + 1]!.toBitVec ++ bytes[offset]!.toBitVec

def highHalf (mapping : LinuxMapping) (base : Address) (offset : Nat) : BitVec 16 :=
  if offset + 4 ≤ bytes.length then halfword (offset + 2)
  else mappedBytes mapping (relativeAddress base (offset + 2)) 2

structure Call where
  entry : RAMMachine
  base : Address
  conn : Address
  spacePtr : Address
  outPtr : Address
  stack : Address
  target : Address

structure Context where
  p : Call
  map : LinuxMapping
  footprint : Nat → Prop
  scope : Address → Nat → MemoryAccessType mem_payload → Prop
  platform : StableOrdinaryRAM p.entry map footprint scope
  pc : p.entry.regs.get? .PC = some p.base
  conn : p.entry.regs.get? .x10 = some p.conn
  space : p.entry.regs.get? .x11 = some p.spacePtr
  output : p.entry.regs.get? .x12 = some p.outPtr
  sp : p.entry.regs.get? .x2 = some p.stack
  ra : p.entry.regs.get? .x1 = some p.target
  stack : p.stack.toNat % 16 = 0
  target : Sail.BitVec.access p.target 0 = 0#1
  misa : p.entry.regs.get? .misa = some 0x800000000014112d#64
  supervisor : p.entry.regs.get? .senvcfg = some 0#64
  machine : p.entry.regs.get? .menvcfg = some 0#64
  privilege : p.entry.regs.get? .cur_privilege = some .User
  mstatus : ∃ m : Address, p.entry.regs.get? .mstatus = some m ∧ _get_Mstatus_MPRV m = 0#1
  mode : ∃ m, (translationMode .User).run p.entry = .ok m p.entry
  stateExtent : extent p.conn connectionSize
  spaceExtent : extent p.spacePtr 8
  outputExtent : extent p.outPtr 8
  codeExtent : p.base.toNat + bytes.length ≤ 2^64
  separateCode : apart p.conn connectionSize p.base bytes.length
  separateSpace : apart p.conn connectionSize p.spacePtr 8
  separateOutput : apart p.conn connectionSize p.outPtr 8
  codeAligned : ∀ i ∈ offsets, Sail.BitVec.access (relativeAddress p.base i) 0 = 0#1
  codeScope : ∀ i ∈ offsets,
    scope (relativeAddress p.base i) 4 (.InstructionFetch ()) ∧
    scope (relativeAddress p.base i) 2 (.InstructionFetch ()) ∧
    scope (relativeAddress p.base i + 2) 2 (.InstructionFetch ())
  code : ∀ i ∈ offsets, InitialFetchGranules map p.entry (relativeAddress p.base i)
    (halfword i) (highHalf map p.base i)
  readScope : scope p.spacePtr 8 (.Load .Data)
  readable : OrdinaryRead map p.entry p.spacePtr 8 (.Load .Data)
  unmasked : (transform_effective_address (.Virtaddr p.spacePtr) (.Load .Data)).run p.entry =
    .ok (.Virtaddr p.spacePtr) p.entry

def inputs (c : Context) : PublicWords :=
  readInputs (fun a => mappedBytes c.map a 8) ⟨c.p.conn, c.p.spacePtr, c.p.outPtr⟩

def referenceMemory (c : Context) :=
  -- The only modeled path rejects before writing.
  c.p.entry.mem

def expectedTrace (c : Context) : List Event :=
  [(relativeAddress c.p.base 0, some (c.p.spacePtr, 8), none),
   (relativeAddress c.p.base 2, none, none),
   (relativeAddress c.p.base 4, none, none),
   (relativeAddress c.p.base 96, none, none),
   (relativeAddress c.p.base 98, none, none)]

def observeAt (base : Word) (s : RAMMachine) : Option Event := do
  let pc ← s.regs.get? .PC
  if (pc - base).toNat = 0 then pure (pc, some (← s.regs.get? .x11, 8), none)
  else pure (pc, none, none)

inductive Fetched (base : Word) : RAMMachine → List Event → RAMMachine → Prop where
  | done (s : RAMMachine) : Fetched base s [] s
  | next {s t u : RAMMachine} {head : Event} {trace : List Event}
      (observation : observeAt base s = some head)
      (step : (retireFetched executeSite).run s = .ok true t)
      (tail : Fetched base t trace u) : Fetched base s (head :: trace) u

def NormalReturn (c : Context) (t : RAMMachine) : Prop :=
  t.regs.get? .PC = some c.p.target ∧ t.regs.get? .x10 = some (result (inputs c)).1 ∧
  ∀ reg : Register, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x10 → reg ≠ .x11 →
    reg ≠ .x13 → t.regs.get? reg = c.p.entry.regs.get? reg

end Quic.PTOPeriodUncapped.RISCV64
