import Expected.QuicShellCloseRISCV64Engine

noncomputable section
namespace Quic.ShellClose.RISCV64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.RISCV64.WordRAM
open Quic.ShellInit.RISCV64 (ReadGrant Holds savedRegs)
open Quic.ShellSockaddr.RISCV64 (read)

def bytes := (image .linuxRV).code
def offsets := (image .linuxRV).offsets
def halfword (off : Nat) : BitVec 16 := bytes[off+1]!.toBitVec ++ bytes[off]!.toBitVec

structure Layout where
  mapping : LinuxMapping
  physical : Nat → Address
  stack : Address
  protectedRAM : Nat → Prop

def Layout.cell (c : Layout) (off : Nat) : Region := ⟨c.physical off,8⟩
def Layout.frame (c : Layout) : Region := ⟨c.stack,112⟩
def Layout.changed (c : Layout) (n : Nat) (x : Address) :=
  c.frame.Contains x ∨ (c.cell 8).Contains x ∨ ∃ i < n, (c.cell (24 + 40 * i)).Contains x

def word (s : RAMMachine) (v : Address) : Word :=
  read s (v+7) ++ read s (v+6) ++ read s (v+5) ++ read s (v+4) ++
  read s (v+3) ++ read s (v+2) ++ read s (v+1) ++ read s v

def mutableRegs : List Register := [.PC,.nextPC,.x2,.x9,.x10,.x17,.x18,.x19]

structure Stable (c : Layout) (s t : RAMMachine) : Prop where
  controls : ∀ r ∉ mutableRegs, t.regs.get? r = s.regs.get? r
  protectedBytes : ∀ i, c.protectedRAM i → t.mem[i]? = s.mem[i]?
  resident : RetainsRAM s t

def highHalf (c : Layout) (p : Key) (off : Nat) :=
  if off+4 ≤ bytes.length then halfword (off+2)
  else mappedBytes c.mapping (plus p.entry (off+2)) 2

def AlignedWord (off : Nat) := off+8 ≤ 176 ∧ off%8 = 0

structure Loaded (c : Layout) (l : Load .linuxRV) (p : Key) (s : RAMMachine) : Prop where
  geometry : Geometry .linuxRV p
  linked : Linked l p c.mapping.byteAt
  pc : s.regs.get? .PC = some p.entry
  ctx : s.regs.get? .x10 = some p.ctx
  sp : s.regs.get? .x2 = some p.sp
  ret : s.regs.get? .x1 = some p.ret
  defined : ∀ r ∈ savedRegs, ∃ v, s.regs.get? r = some v
  retAligned : Sail.BitVec.access p.ret 0 = 0#1
  misa : s.regs.get? .misa = some 0x800000000014112d#64
  supervisor : s.regs.get? .senvcfg = some 0#64
  machine : s.regs.get? .menvcfg = some 0#64
  privilege : s.regs.get? .cur_privilege = some .User
  alignedCode : ∀ off ∈ offsets, Sail.BitVec.access (plus p.entry off) 0 = 0#1
  program : ∀ t, Stable c s t → ∀ off ∈ offsets,
    InitialFetchGranules c.mapping t (plus p.entry off) (halfword off) (highHalf c p off)
  stackValid : c.frame.Valid
  context : ∀ off, AlignedWord off → (c.cell off).Valid ∧ (c.cell off).Disjoint c.frame
  separate : ∀ i j, AlignedWord i → AlignedWord j → i ≠ j → (c.cell i).Disjoint (c.cell j)
  backing : ∀ off, AlignedWord off → ∀ x, (c.cell off).Contains x → (s.mem[x.toNat]?).isSome
  stackSafe : ∀ x, c.frame.Contains x → ¬ c.protectedRAM x.toNat
  outputsSafe : ∀ x, (c.cell 8).Contains x ∨ (∃ i < 4, (c.cell (24 + 40 * i)).Contains x) →
    ¬ c.protectedRAM x.toNat
  contextRead : ∀ t, Stable c s t → ∀ off, AlignedWord off →
    ReadGrant t (plus p.ctx off) (word t (c.physical off))
  contextWrite : ∀ t, Stable c s t → ∀ off, off = 8 ∨ (∃ i < 4, off = 24 + 40 * i) →
    OrdinaryWordWrite t (plus p.ctx off) (c.physical off)
  save : ∀ t, Stable c s t → ∀ i, i+8 ≤ 112 → i%8 = 0 →
    OrdinaryWordWrite t (plus (p.frame .linuxRV) i) (plus c.stack i)
  restore : ∀ t, Stable c s t → ∀ i, i+8 ≤ 112 → i%8 = 0 →
    ∀ v, Holds t (plus c.stack i) v → ReadGrant t (plus (p.frame .linuxRV) i) v

def ABI (s t : RAMMachine) :=
  t.regs.get? .PC = s.regs.get? .x1 ∧
  ∀ r ∉ [Register.PC,.nextPC,.x10,.x17], t.regs.get? r = s.regs.get? r

def model (c : Layout) : Model .linuxRV where
  CPU := RAMMachine
  engine := engine
  loaded := Loaded c
  abi := ABI
  status := fun t => t.regs.get? .x10
  wordAt := fun _ t off => some (word t (c.physical off))
  frame := fun _ n s t => RetainsRAM s t ∧ ∀ x, ¬ c.changed n x →
    t.mem[x.toNat]? = s.mem[x.toNat]?
  plan := plan .linuxRV

def LinuxExpected := ∀ c, Equal (model c).requirements

end Quic.ShellClose.RISCV64
