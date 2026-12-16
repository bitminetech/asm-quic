import Models.RISCV64Resident
import Expected.QuicRangesRemoveRISCV64Iteration

noncomputable section
namespace Quic.RangesRemove.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

def count (c : RunContext) : Address := (mappedBytes (c.map c.initial) c.space 1).zeroExtend 64
def index (c : RunContext) : Address := wordAt c c.initial c.indexPtr

def copyLoop (c : RunContext) (s : RAMMachine) (i fuel : Nat) : RAMMachine :=
  Nat.rec (motive := fun _ => RAMMachine → Nat → RAMMachine)
    (fun state _ => state) (fun _ rest state cursor => rest (copyState c state cursor) (cursor+1))
    fuel s i

def callRAM (c : RunContext) : RAMMachine :=
  let n := (count c).toNat
  let i := (index c).toNat
  if n ≤ (capacity c).toNat ∧ i < n then
    patchRAM (copyLoop c c.initial i (n - 1 - i)) (c.physical c.space) ((count c - 1).truncate 8)
  else c.initial

def callSteps (c : RunContext) : Nat :=
  let n := (count c).toNat
  let i := (index c).toNat
  if (capacity c).toNat < n then 6 else if n ≤ i then 7 else 12 + 10 * (n - 1 - i)

structure CallEntry (c : RunContext) (p : ScalarInputs) : Prop where
  live : Platform c
  pc : c.initial.regs.get? .PC = some (c.addr 0)
  regs : ScalarRegisters p c.initial
  linkAligned : Sail.BitVec.access p.link 0 = 0#1
  space : p.space = c.space
  indexPtr : c.initial.regs.get? .x11 = some c.indexPtr

structure Returned (c : RunContext) (s : RAMMachine) (target status : Address) : Prop where
  pc : s.regs.get? .PC = some target
  code : s.regs.get? .x10 = some status
  live : ResidentFrame c.footprint c.initial s
  link : s.regs.get? .x1 = some target
  registers : ∃ q, ScalarRegisters q s

def ExitExpected : Prop :=
  ∀ c p s n, Platform c → LoopHead c p s (n-1) n → 0 < n → n ≤ (capacity c).toNat →
    ∃ t, (retireSteps 6).run s = .ok true t ∧ Returned c t p.link 0 ∧
      t.mem = (patchRAM s (c.physical c.space) ((BitVec.ofNat 64 n - 1).truncate 8)).mem

def EntryExpected : Prop :=
  ∀ c p, CallEntry c p →
    let n := (count c).toNat
    let i := (index c).toNat
    if (capacity c).toNat < n then
      ∃ t, (retireSteps 6).run c.initial = .ok true t ∧ Returned c t p.link 2 ∧ t.mem = c.initial.mem
    else if n ≤ i then
      ∃ t, (retireSteps 7).run c.initial = .ok true t ∧ Returned c t p.link 2 ∧ t.mem = c.initial.mem
    else
      ∃ t q, (retireSteps 6).run c.initial = .ok true t ∧ LoopHead c q t i n ∧
        q.link = p.link ∧ t.mem = c.initial.mem

def CallExpected : Prop :=
  ∀ c p, CallEntry c p →
    ∃ t, (retireSteps (callSteps c)).run c.initial = .ok true t ∧ callSteps c ≤ 62 ∧
      Returned c t p.link (Quic.RangesRemove.status (count c).toNat (index c).toNat (capacity c).toNat).toBitVec ∧
      t.mem = (callRAM c).mem

end Quic.RangesRemove.RISCV64
