import Models.RISCV64Resident
import Expected.QuicRangeInsertRISCV64Iteration

noncomputable section
namespace Quic.RangeInsert.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

structure CallEntry (c : RunContext) (p : ScalarInputs) : Prop where
  platform : Platform c
  pc : c.initial.regs.get? .PC = some c.base
  regs : ScalarRegisters p c.initial
  space : p.space = c.space
  indexPtr : p.index = c.indexPtr
  pnPtr : c.initial.regs.get? .x12 = some c.pnPtr
  linkAligned : Sail.BitVec.access p.link 0 = 0#1

def count (c : RunContext) : Address := wordAt c c.initial (c.space + 72)
def index (c : RunContext) : Address := wordAt c c.initial c.indexPtr
def packet (c : RunContext) : Address := wordAt c c.initial c.pnPtr

def cursorStart (c : RunContext) : Nat := min (count c).toNat 11

structure Returned (c : RunContext) (t : RAMMachine) (link code : Address) : Prop where
  pc : t.regs.get? .PC = some link
  result : t.regs.get? .x10 = some code
  live : ResidentFrame c.footprint c.initial t

def rejectTrace (c : RunContext) : List Event := [event c 84, event c 86]
def discardTrace (c : RunContext) : List Event := [event c 80, event c 82]

def entryTrace (c : RunContext) : List Event :=
  [event c 0 (some (.read (c.space + 72))), event c 2 (some (.read c.indexPtr)), event c 4, event c 6] ++
    if 12 < (count c).toNat then rejectTrace c
    else event c 10 ::
      if (count c).toNat < (index c).toNat then rejectTrace c
      else event c 14 ::
        if (index c).toNat = 12 then discardTrace c
        else [event c 18] ++
          (if (count c).toNat = 12 then [event c 22] else []) ++
          [event c 24 (some (.read c.pnPtr)), event c 26, event c 30]

def EntryExpected : Prop :=
  ∀ c p, CallEntry c p →
    let n := (count c).toNat
    let i := (index c).toNat
    if n ≤ 12 ∧ i ≤ n ∧ i < 12 then
      ∃ t q, Traced c (entryTrace c) c.initial t ∧ LoopHead c q t (cursorStart c) ∧
        q.link = p.link ∧ q.index = index c ∧ q.count = BitVec.ofNat 64 (cursorStart c) ∧
        t.regs.get? .x12 = some (packet c) ∧ t.mem = c.initial.mem
    else
      ∃ t, Traced c (entryTrace c) c.initial t ∧
        Returned c t p.link (Quic.RangeInsert.status n i).toBitVec ∧ t.mem = c.initial.mem

end Quic.RangeInsert.RISCV64
