import Expected.QuicMayElicitRVFetch
import Expected.QuicMayElicitRVCall
import Models.RISCV64WordRAM

noncomputable section
namespace Quic.MayElicit.RVImage

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

def atOffset (i : Nat) : Address := (coordinates .linuxRV).gate + BitVec.ofNat 64 i

def executePrefix (inst : instruction) : SailM ExecutionResult :=
  let expanded := match inst with
    | .C_ADDI16SP x => execute_C_ADDI16SP x
    | .C_ADDI4SPN (dst, off) => execute_C_ADDI4SPN dst off
    | .C_SDSP (off, src) => execute_C_SDSP off src
    | _ => .Illegal_Instruction ()
  match expanded with
  | .ExecuteAs (.ITYPE (imm, src, dst, .ADDI)) => execute_ITYPE imm src dst .ADDI
  | .ExecuteAs (.STORE (imm, src, base, 8)) => execute_STORE imm src base 8
  | _ => pure (.Illegal_Instruction ())

def prefixSteps : Nat → SailM Bool
  | 0 => pure true
  | i + 1 => do
    let done ← prefixSteps i
    if done then retireFetched executePrefix else pure false

structure Args where
  initial : RAMMachine
  sp : Address
  ra : Address
  conn : Address
  packet : Address
  space : Address
  needs : Address
  out : Address
  physical : Address → Address
  mapping : LinuxMapping

def stack (a : Args) := a.sp - 64
def dest (a : Args) (off : Address) := a.physical (stack a + off)
def slots : List Address := [48, 0, 8, 16, 24, 32]

def saved (a : Args) : RAMMachine :=
  [(48, a.ra), (0, a.conn), (8, a.packet), (16, a.space), (24, a.needs), (32, a.out)].foldl
    (fun s p => patchWord s (dest a p.1) p.2) a.initial

def Frame (a : Args) (s : RAMMachine) : Prop :=
  (∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x2 → r ≠ .x11 →
     s.regs.get? r = a.initial.regs.get? r) ∧
  ∀ i, (∀ k ∈ slots, ∀ j, j < 8 → i ≠ (dest a k + BitVec.ofNat 64 j).toNat) →
    s.mem[i]? = a.initial.mem[i]?

/-- Stable Linux mappings over the six private stack stores. The platform
grants executable code and writable slots for any values in those slots.
The actual values written and all register changes are derived by execution. -/
structure PrefixEntry (a : Args) : Prop where
  pc : a.initial.regs.get? .PC = some (atOffset 0)
  sp : a.initial.regs.get? .x2 = some a.sp
  ra : a.initial.regs.get? .x1 = some a.ra
  conn : a.initial.regs.get? .x10 = some a.conn
  packet : a.initial.regs.get? .x11 = some a.packet
  space : a.initial.regs.get? .x12 = some a.space
  needs : a.initial.regs.get? .x13 = some a.needs
  out : a.initial.regs.get? .x14 = some a.out
  isa : a.initial.regs.get? .misa = some 0x800000000014112d#64
  user : a.initial.regs.get? .cur_privilege = some .User
  supervisor : a.initial.regs.get? .senvcfg = some 0#64
  machine : a.initial.regs.get? .menvcfg = some 0#64
  executable : ∀ i : Fin 20, a.mapping.executable (atOffset i)
  fetches : ∀ s, Frame a s → ∀ i : Nat, i ≤ 8 →
    InitialFetchGranules a.mapping s (atOffset (2 * i)) (halfword (2 * i)) (halfword (2 * i + 2))
  aligned : ∀ k ∈ slots, (stack a + k).toNat % 8 = 0
  writes : ∀ s, Frame a s → ∀ k ∈ slots, OrdinaryWordWrite s (stack a + k) (dest a k)

def PrefixExpected : Prop :=
  ∀ a, PrefixEntry a → ∃ c u,
    (prefixSteps 8).run a.initial = .ok true c ∧ RVCall.Entry a.mapping c ∧
    (retireFetched RVCall.dispatch).run c = .ok true u ∧
    u.regs.get? .PC = some RVCall.target ∧ u.regs.get? .x1 = some (RVCall.pc + 4) ∧
    u.regs.get? .x2 = some (stack a) ∧ u.regs.get? .x10 = some a.conn ∧
    u.regs.get? .x11 = some (stack a + 40) ∧ u.mem = (saved a).mem ∧ Frame a c

end Quic.MayElicit.RVImage
