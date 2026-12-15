import Expected.QuicDropSpaceRecordsRISCV64Prologue

noncomputable section
namespace Quic.DropSpaceRecords.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

def savePC (base : Address) (n : Nat) : Address := base + BitVec.ofNat 64 (2+2*n)

def saveState (s : RAMMachine) (base sp : Address) (physical value : Nat → Address) : Nat → RAMMachine
  | 0 => afterAllocation s base sp
  | n+1 => afterSave (saveState s base sp physical value n) (savePC base n) (physical n) (value n)

inductive ProloguePath : RAMMachine → List Address → RAMMachine → Prop where
  | done (s : RAMMachine) : ProloguePath s [] s
  | next {s intermediate out : RAMMachine} {pc : Address} {pcs : List Address}
      (atPC : s.regs.get? .PC = some pc)
      (step : (retireFetched executePrologue).run s = .ok true intermediate)
      (tail : ProloguePath intermediate pcs out) : ProloguePath s (pc :: pcs) out

structure SaveChainEntry (s : RAMMachine) (base sp : Address) (physical value : Nat → Address) : Prop where
  stack : s.regs.get? .x2 = some sp
  atEntry : s.regs.get? .PC = some base
  entryAligned : Sail.BitVec.access base 0 = 0#1
  zca : (currentlyEnabled .Ext_Zca).run s = .ok true s
  noLandingPad : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  fetchEntry : ∃ mapping, InitialFetchGranules mapping s base (halfword 0) (halfword 2)
  saveGrant : ∀ slot : Fin 13,
    let pc := savePC base slot.val
    let q := saveState s base sp physical value slot.val
    let stage := put q .nextPC (pc+2)
    Sail.BitVec.access pc 0 = 0#1 ∧
    (currentlyEnabled .Ext_Zca).run q = .ok true q ∧
    (currentlyEnabled .Ext_Zicfilp).run q = .ok false q ∧
    (∃ mapping, InitialFetchGranules mapping q pc (halfword (saveOffset slot)) (halfword (saveOffset slot+2))) ∧
    (rX_bits (.Regidx (saveRegister slot))).run stage = .ok (value slot.val) stage ∧
    (saveSlot (frameStack sp) slot).toNat % 8 = 0 ∧
    OrdinaryWordWrite stage (saveSlot (frameStack sp) slot) (physical slot.val)

def SaveChainExpected : Prop :=
  ∀ s base sp physical value, SaveChainEntry s base sp physical value →
    let final := saveState s base sp physical value 13
    ProloguePath s (base :: (List.range 13).map (savePC base)) final ∧
    final.regs.get? .PC = some (base+28) ∧ final.regs.get? .x2 = some (frameStack sp) ∧
    ∀ i, (∀ slot < 13, ∀ j < 8, i ≠ (physical slot + BitVec.ofNat 64 j).toNat) →
      final.mem[i]? = s.mem[i]?

end Quic.DropSpaceRecords.RISCV64
