import Proofs.QuicDropSpaceRecordsRISCV64Config
import Proofs.QuicDropSpaceRecordsRISCV64RowOps

noncomputable section
namespace Quic.DropSpaceRecords.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget (TraceEvent relativeAddress)
open Quic.Put24.Contract (Load)
open Registered (Public Input Loan Buffers Loaded Valid Mirrors Fits)
set_option maxRecDepth 50000
set_option maxHeartbeats 850000
set_option linter.unusedSimpArgs false

open Quic.CloseTimer.RISCV64 (wordRegs)
variable {g : Guest} {m t : RAMMachine}

open Registered (w wn offset conn position)
variable {d : Bytes} {i : Nat}

structure Seen (g : Guest) (i : Nat) (d : Bytes) (m : RAMMachine) : Prop extends Loop g (i+1) d m where
  loc : m.regs.get? .x10 = some (outAt g (position g.a.r i))
  row : m.regs.get? .x20 = some (w (info d g.a.r i))

theorem observeRow (h : Grants g) (f : Loop g i d m) (hi : i < g.a.r.count)
    (pc : At g m 66) (slotVal : g.word m (slot g 120) = w (position g.a.r i)) :
    ∃ t, Chain g m (probeRows g.key i) t ∧ Seen g i d t ∧
      At g t (if live (info d g.a.r i) then 88 else 40) := by
  let ptr := outAt g (position g.a.r i)
  let row := info d g.a.r i
  have ptrEq : w (position g.a.r i) + g.out = ptr := by rw [BitVec.add_comm];rfl
  have loc : ptr + 16 = atInfo g.key i := Registered.endpoint i g.out
  have inc : w i + 1 = w (i+1) := (BitVec.ofNat_add _ _).symm
  obtain ⟨perm,align,_⟩ := h.info hi
  have p66 := run66 h f.toFrame pc f.sp
  rw [slotVal] at p66
  let s68 := assign g m 68 .x10 (w (position g.a.r i))
  have f68 : Current g d s68 := f.assignAt _ _ _ (by decide) (by decide)
  have r68_10 : s68.regs.get? .x10 = some (w (position g.a.r i)) := by
    simp (disch := decide) only [s68,assign,phase,read_put_other,read_put]
  have r68_25 : s68.regs.get? .x25 = some g.out := by
    simp (disch := decide) only [s68,assign,phase,read_put_other,read_put,f.statePtr]
  have p68 := run68 h f68.toFrame (read_put _ _ _) r68_10 r68_25
  rw [ptrEq] at p68
  let s70 := assign g s68 70 .x10 ptr
  have f70 : Current g d s70 := f68.assignAt _ _ _ (by decide) (by decide)
  have r70_19 : s70.regs.get? .x19 = some (w i) := by
    simp (disch := decide) only [s70,s68,assign,phase,read_put_other,read_put,f.idx]
  have p70 := run70 h f70.toFrame (read_put _ _ _) r70_19
  rw [inc] at p70
  let s72 := assign g s70 72 .x19 (w (i+1))
  have f72 : Current g d s72 := f70.assignAt _ _ _ (by decide) (by decide)
  have r72_10 : s72.regs.get? .x10 = some ptr := by
    simp (disch := decide) only [s72,s70,s68,assign,phase,read_put_other,read_put]
  have p72 := run72 h f72.toFrame (read_put _ _ _) r72_10 ⟨rfl,.inl (by rw [loc];exact perm)⟩ (by rw [loc];exact align)
  rw [loc,f72.info h hi] at p72
  let s76 := assign g s72 76 .x20 (w row)
  have f76 : Current g d s76 := f72.assignAt _ _ _ (by decide) (by decide)
  have p76 := run76 h f76.toFrame (read_put _ _ _)
  let s80 := assign g s76 80 .x6 16777216
  have f80 : Current g d s80 := f76.assignAt _ _ _ (by decide) (by decide)
  have r80_20 : s80.regs.get? .x20 = some (w row) := by
    simp (disch := decide) only [s80,s76,s72,s70,s68,assign,phase,read_put_other,read_put]
  have r80_6 : s80.regs.get? .x6 = some 16777216 := by
    simp (disch := decide) only [s80,s76,s72,s70,s68,assign,phase,read_put_other,read_put]
  have p80 := run80 h f80.toFrame (read_put _ _ _) r80_20 r80_6
  let s84 := assign g s80 84 .x5 (w row &&& 0x1000000#64)
  have f84 : Current g d s84 := f80.assignAt _ _ _ (by decide) (by decide)
  have flags : s84.regs.get? .x5 = some (w row &&& 0x1000000#64) := by
    simp (disch := decide) only [s84,assign,read_put_other,read_put]
  have skip : (w row &&& 0x1000000#64) = 0#64 ↔ ¬ live (info d g.a.r i) = true := by
    change _ ↔ ¬live row = true
    rw [← Registered.liveMask];simp
  by_cases yes : live (info d g.a.r i) = true
  · rw [if_pos yes]
    have last := run84Fall h f84.toFrame (read_put _ _ _) flags (fun e => skip.mp e yes)
    refine ⟨_,p66.append (p68.append (p70.append (p72.append (p76.append (p80.append (last)))))),⟨⟨⟨f84.goTo 88,?_,?_,?_⟩,?_⟩,?_,?_⟩,read_put _ _ _⟩
    all_goals simp (disch := decide) only [hop,go,s84,s80,s76,s72,s70,s68,assign,phase,read_put_other,read_put,
      f.base,f.space,f.statePtr,ptr,row]
  · rw [if_neg yes]
    have last := run84Taken h f84.toFrame (read_put _ _ _) flags (skip.mpr yes)
    refine ⟨_,p66.append (p68.append (p70.append (p72.append (p76.append (p80.append (last)))))),⟨⟨⟨f84.hopTo 88 40,?_,?_,?_⟩,?_⟩,?_,?_⟩,read_put _ _ _⟩
    all_goals simp (disch := decide) only [hop,go,s84,s80,s76,s72,s70,s68,assign,phase,read_put_other,read_put,
      f.base,f.space,f.statePtr,ptr,row]


end Quic.DropSpaceRecords.RISCV64
