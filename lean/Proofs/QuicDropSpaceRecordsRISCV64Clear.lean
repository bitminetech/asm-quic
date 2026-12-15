import Proofs.QuicDropSpaceRecordsRISCV64Config
import Proofs.QuicDropSpaceRecordsRISCV64Probe

noncomputable section
namespace Quic.DropSpaceRecords.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget (TraceEvent relativeAddress)
open Quic.Put24.Contract (Load)
open Registered (Public Input Loan Buffers Loaded Valid Mirrors Fits)
set_option maxRecDepth 50000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

open Quic.CloseTimer.RISCV64 (wordRegs)
variable {g : Guest} {m t : RAMMachine}

open Registered (w wn offset conn position)
variable {d : Bytes} {i : Nat}

theorem clearRecord (h : Grants g) (f : Seen g i d m) (pc : At g m 100)
    (hi : i < g.a.r.count) (isLive : live (info d g.a.r i) = true) :
    ∃ t, Chain g m (clearRows g.key i) t ∧
      Loop g (i+1) (writeWord d (g.a.r.infoOffset i) (retire (info d g.a.r i))) t ∧
      t.regs.get? .x20 = some (w (info d g.a.r i)) ∧
      At g t (if inFlight (info d g.a.r i) then 128 else 40) := by
  let row := info d g.a.r i
  let newData := writeWord d (g.a.r.infoOffset i) (retire row)
  have small : row < 2^64 := readBound _ _
  have mask : w row &&& 0xfffffffffeffffff = w (retire row) := Registered.retireMask small isLive
  have bound : retire row < 2^64 := by unfold retire;omega
  obtain ⟨perm,align,al⟩ := h.info hi
  have p100 := run100 h f.toFrame pc f.row
  let s102 := assign g m 102 .x5 (w row)
  have f102 : Current g d s102 := f.assignAt _ _ _ (by decide) (by decide)
  have p102 := run102 h f102.toFrame (read_put _ _ _)
  let s106 := assign g s102 106 .x31 0xffffffffff000000
  have f106 : Current g d s106 := f102.assignAt _ _ _ (by decide) (by decide)
  have r106_31 : s106.regs.get? .x31 = some 0xffffffffff000000 := by
    simp (disch := decide) only [s106,s102,assign,phase,read_put_other,read_put]
  have p106 := run106 h f106.toFrame (read_put _ _ _) r106_31
  let s108 := assign g s106 108 .x31 0xfffffffffeffffff
  have f108 : Current g d s108 := f106.assignAt _ _ _ (by decide) (by decide)
  have r108_5 : s108.regs.get? .x5 = some (w row) := by
    simp (disch := decide) only [s108,s106,s102,assign,phase,read_put_other,read_put]
  have r108_31 : s108.regs.get? .x31 = some 0xfffffffffeffffff := by
    simp (disch := decide) only [s108,s106,s102,assign,phase,read_put_other,read_put]
  have p108 := run108 h f108.toFrame (read_put _ _ _) r108_5 r108_31
  rw [mask] at p108
  let s112 := assign g s108 112 .x5 (w (retire row))
  have f112 : Current g d s112 := f108.assignAt _ _ _ (by decide) (by decide)
  have loc : outAt g (position g.a.r i)+16 = atInfo g.key i := Registered.endpoint i g.out
  have r10 : s112.regs.get? .x10 = some (outAt g (position g.a.r i)) := by
    simp (disch := decide) only [s112,s108,s106,s102,assign,phase,read_put_other,f.loc]
  have r5 : s112.regs.get? .x5 = some (w (retire row)) := by
    simp (disch := decide) only [s112,assign,read_put_other,read_put]
  have p112 := run112 h f112.toFrame (read_put _ _ _) r10 r5 (by rw [loc];exact perm) (by rw [loc];exact align)
  rw [loc] at p112
  let s116 := put (writeState g (phase g s112 116) (g.a.r.infoOffset i) (w (retire row))) .PC (spot g 116)
  have f116 : Current g newData s116 :=
    ((f112.set .nextPC (spot g 116) (by decide) (by decide)).update h (h.valid.info hi) al bound).set
      .PC (spot g 116) (by decide) (by decide)
  have r20 : s116.regs.get? .x20 = some (w row) := by
    simp (disch := decide) only [s116,writeState,wordRegs,s112,s108,s106,s102,assign,phase,read_put_other,f.row,row]
  have p116 := run116 h f116.toFrame (read_put _ _ _) r20
  let s120 := assign g s116 120 .x5 (w row >>> (24 : Nat))
  have f120 : Current g newData s120 := f116.assignAt _ _ _ (by decide) (by decide)
  have r120_5 : s120.regs.get? .x5 = some (w row >>> (24 : Nat)) := by
    simp (disch := decide) only [s120,assign,phase,read_put_other,read_put]
  have p120 := run120 h f120.toFrame (read_put _ _ _) r120_5
  let s124 := assign g s120 124 .x5 ((w row >>> (24 : Nat)) &&& 4#64)
  have f124 : Current g newData s124 := f120.assignAt _ _ _ (by decide) (by decide)
  have flags : s124.regs.get? .x5 = some ((w row >>> (24 : Nat)) &&& 4#64) := by
    simp (disch := decide) only [s124,assign,read_put_other,read_put]
  have skip : ((w row >>> (24 : Nat)) &&& 4#64) = 0#64 ↔ ¬inFlight (info d g.a.r i) = true := by
    change _ ↔ ¬inFlight row = true
    rw [← Registered.flightMask];simp
  by_cases yes : inFlight (info d g.a.r i) = true
  · rw [if_pos yes]
    have last := run124Fall h f124.toFrame (read_put _ _ _) flags (fun e => skip.mp e yes)
    refine ⟨_,p100.append (p102.append (p106.append (p108.append (p112.append (p116.append (p120.append last)))))),⟨⟨f124.goTo 128,?_,?_,?_⟩,?_⟩,?_,read_put _ _ _⟩
    all_goals simp (disch := decide) only [hop,go,s124,s120,s116,writeState,wordRegs,s112,s108,s106,s102,assign,phase,
      read_put_other,read_put,f.base,f.space,f.statePtr,f.idx,f.row]
  · rw [if_neg yes]
    have last := run124Taken h f124.toFrame (read_put _ _ _) flags (skip.mpr yes)
    refine ⟨_,p100.append (p102.append (p106.append (p108.append (p112.append (p116.append (p120.append last)))))),⟨⟨f124.hopTo 128 40,?_,?_,?_⟩,?_⟩,?_,read_put _ _ _⟩
    all_goals simp (disch := decide) only [hop,go,s124,s120,s116,writeState,wordRegs,s112,s108,s106,s102,assign,phase,
      read_put_other,read_put,f.base,f.space,f.statePtr,f.idx,f.row]


end Quic.DropSpaceRecords.RISCV64
