import Models.QuicCrxTouchesRISCV64
import Models.RISCV64StableRAM
import Models.RISCV64WordRAM

noncomputable section
namespace Quic.CrxTouches.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

def fetchDecode : SailM (Option (Nat × instruction)) := do
  match ← fetch () with
  | .F_RVC word => return some (2, expand (← encdec_compressed_backwards word))
  | .F_Base word => return some (4, expand (← encdec_backwards word))
  | _ => return none

def executeExpanded : instruction → SailM ExecutionResult
  | .LOAD (imm, src, dst, signed, size) => execute_LOAD imm src dst signed size
  | .STORE (imm, src, dst, size) => execute_STORE imm src dst size
  | .ITYPE (imm, src, dst, .ADDI) => execute_ITYPE imm src dst .ADDI
  | .BTYPE (off, rhs, lhs, .BLTU) => execute_BTYPE off rhs lhs .BLTU
  | .BTYPE (off, rhs, lhs, .BEQ) => execute_BTYPE off rhs lhs .BEQ
  | .JALR (off, src, dst) => execute_JALR off src dst
  | _ => pure (.Illegal_Instruction ())

def retire : SailM Bool := retireFetched (fun instr => executeExpanded (expand instr))

def sitePC (base : Address) (site : Nat) : Address := base + BitVec.ofNat 64 site

def sequential (s : RAMMachine) (base : Address) (site width : Nat) : RAMMachine :=
  put s .nextPC (sitePC base site + BitVec.ofNat 64 width)

structure Ready (mapping : LinuxMapping) (base : Address) (m : RAMMachine) (site : Nat) : Prop where
  pc : m.regs.get? .PC = some (sitePC base site)
  aligned : Sail.BitVec.access (sitePC base site) 0 = 0#1
  compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m
  landing : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m
  fetch : InitialFetchGranules mapping m (sitePC base site) (halfword site) (halfword (site + 2))

inductive Arg where
  | a0 | a1 | a2 | a3 | a4 | a5 | a6 | a7
  deriving DecidableEq

def Arg.index : Arg → BitVec 5
  | .a0 => 10 | .a1 => 11 | .a2 => 12 | .a3 => 13
  | .a4 => 14 | .a5 => 15 | .a6 => 16 | .a7 => 17

def Arg.reg : Arg → Register
  | .a0 => .x10 | .a1 => .x11 | .a2 => .x12 | .a3 => .x13
  | .a4 => .x14 | .a5 => .x15 | .a6 => .x16 | .a7 => .x17

theorem Arg.width (arg : Arg) : RegisterType arg.reg = Address := by cases arg <;> rfl

def Arg.has (m : RAMMachine) (arg : Arg) (v : Address) : Prop :=
  m.regs.get? arg.reg = some (cast arg.width.symm v)

def Arg.put (m : RAMMachine) (arg : Arg) (v : Address) : RAMMachine :=
  Quic.RISCV64.LinuxRAM.put m arg.reg (cast arg.width.symm v)

def SameEnvironment (s t : RAMMachine) : Prop :=
  t.mem = s.mem ∧ ∀ reg, reg ≠ .PC → reg ≠ .nextPC → (∀ arg : Arg, reg ≠ arg.reg) →
    t.regs.get? reg = s.regs.get? reg

structure LoadRAM (mapping : LinuxMapping) (s : RAMMachine) (a : Address) : Prop where
  unmasked : (transform_effective_address (.Virtaddr a) (.Load .Data)).run s =
    .ok (.Virtaddr a) s
  flags : ∃ status mode, s.regs.get? .mstatus = some status ∧
    _get_Mstatus_MPRV status = 0#1 ∧ s.regs.get? .cur_privilege = some .User ∧
    (translationMode .User).run s = .ok mode s
  ram : OrdinaryRead mapping s a 8 (.Load .Data)
  aligned : a.toNat % 8 = 0

def word (mapping : LinuxMapping) (a : Address) : Address := mappedBytes mapping a 8

def At (base : Address) (site : Nat) (s : RAMMachine) : Prop :=
  s.regs.get? .PC = some (sitePC base site)

/-- Stable normal-RAM fetch and instruction-profile transport. Projection of
    the live linked pages into the Sail machine is a platform premise. -/
structure Runtime (mapping : LinuxMapping) (base : Address) (initial : RAMMachine) : Prop where
  fetched : ∀ s site, SameEnvironment initial s → At base site s → site ∈ sites →
    Ready mapping base s site
  compressed : ∀ s, SameEnvironment initial s → (currentlyEnabled .Ext_Zca).run s = .ok true s

def ReadPair (mapping : LinuxMapping) (initial : RAMMachine) (a : Address) : Prop :=
  ∀ s, SameEnvironment initial s → LoadRAM mapping s a ∧ LoadRAM mapping s (a + 8)

def ReadWindow (mapping : LinuxMapping) (initial : RAMMachine) (a : Address) : Nat → Prop
  | 0 => True
  | n+1 => ReadPair mapping initial a ∧ ReadWindow mapping initial (a+16) n

structure Inputs (s : RAMMachine) (ranges query output : Address) : Prop where
  rangesReg : Arg.a0.has s ranges
  queryReg : Arg.a1.has s query
  outputReg : Arg.a2.has s output

structure OutputRAM (mapping : LinuxMapping) (base : Address) (initial : RAMMachine)
    (output physical : Address) : Prop where
  writable : ∀ s, SameEnvironment initial s → OrdinaryWordWrite s output physical
  aligned : output.toNat % 8 = 0
  runtime : ∀ value, Runtime mapping base (patchWord initial physical value)
  landing : ∀ value s, SameEnvironment (patchWord initial physical value) s →
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s

/-- Coherent projection of the virtual loans onto distinct ordinary RAM.
    Unmapped addresses have the same default byte before and after execution. -/
structure OutputProjection (mapping : LinuxMapping) (initial : RAMMachine)
    (output physical : Address) where
  translate : Address → Option Address
  initialView : ∀ a, mapping.byteAt a =
    ((translate a).bind fun p => initial.mem[p.toNat]?).getD 0
  outputView : ∀ i, i < 8 →
    translate (output + BitVec.ofNat 64 i) = some (physical + BitVec.ofNat 64 i)
  noAlias : ∀ a p, translate a = some p → ∀ i, i < 8 →
    p = physical + BitVec.ofNat 64 i → a = output + BitVec.ofNat 64 i

def OutputProjection.bytes {mapping : LinuxMapping} {initial : RAMMachine}
    {output physical : Address} (view : OutputProjection mapping initial output physical)
    (s : RAMMachine) : Address → BitVec 8 :=
  fun a => ((view.translate a).bind fun p => s.mem[p.toNat]?).getD 0

end Quic.CrxTouches.RISCV64
