import Proofs.QuicDropSpaceRecordsRISCV64Config
import Proofs.QuicDropSpaceRecordsRISCV64DebitOps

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

theorem subtract (h : Grants g) (f : Loop g (i+1) d m) (pc : At g m 128)
    (row : Nat) (old : m.regs.get? .x20 = some (w row)) (small : row < 2^64) :
    ∃ t, Chain g m (subRows g.key) t ∧ Loop g (i+1) d t ∧
      t.regs.get? .x28 = some (w (readWord d (flight g.a.q)) - w (packetSize row)) ∧
      At g t (if readWord d (flight g.a.q) < packetSize row then 152 else 154) := by
  let val := readWord d (flight g.a.q)
  have mask : w row &&& 65535 = w (packetSize row) := Registered.sizeMask small
  have off : connection g.key+2047+177 = connection g.key+2224 := by simp [BitVec.add_assoc]
  obtain ⟨perm,align⟩ := h.header (j := 2224) (by decide) (by decide)
  have p128 := run128 h f.toFrame pc
  let s130 := assign g m 130 .x6 65536
  have f130 : Current g d s130 := f.assignAt _ _ _ (by decide) (by decide)
  have r130_6 : s130.regs.get? .x6 = some 65536 := by
    simp (disch := decide) only [s130,assign,phase,read_put_other,read_put]
  have p130 := run130 h f130.toFrame (read_put _ _ _) r130_6
  let s132 := assign g s130 132 .x6 65535
  have f132 : Current g d s132 := f130.assignAt _ _ _ (by decide) (by decide)
  have r132_20 : s132.regs.get? .x20 = some (w row) := by
    simp (disch := decide) only [s132,s130,assign,phase,read_put_other,read_put,old]
  have r132_6 : s132.regs.get? .x6 = some 65535 := by
    simp (disch := decide) only [s132,s130,assign,phase,read_put_other,read_put]
  have p132 := run132 h f132.toFrame (read_put _ _ _) r132_20 r132_6
  rw [mask] at p132
  let s136 := assign g s132 136 .x5 (w (packetSize row))
  have f136 : Current g d s136 := f132.assignAt _ _ _ (by decide) (by decide)
  have r136_9 : s136.regs.get? .x9 = some (connection g.key) := by
    simp (disch := decide) only [s136,s132,s130,assign,phase,read_put_other,read_put,f.base]
  have p136 := run136 h f136.toFrame (read_put _ _ _) r136_9
  let s140 := assign g s136 140 .x31 (connection g.key + 2047)
  have f140 : Current g d s140 := f136.assignAt _ _ _ (by decide) (by decide)
  have r140_31 : s140.regs.get? .x31 = some (connection g.key + 2047) := by
    simp (disch := decide) only [s140,s136,s132,s130,assign,phase,read_put_other,read_put]
  have load : g.word s140 (connection g.key+2224) = w val := f140.header h (j := 2224) (by decide)
  have p140 := run140 h f140.toFrame (read_put _ _ _) r140_31 ⟨rfl,.inl (by rw [off];exact perm)⟩ (by rw [off];exact align)
  rw [off,load] at p140
  let s144 := assign g s140 144 .x7 (w val)
  have f144 : Current g d s144 := f140.assignAt _ _ _ (by decide) (by decide)
  have r144_7 : s144.regs.get? .x7 = some (w val) := by
    simp (disch := decide) only [s144,s140,s136,s132,s130,assign,phase,read_put_other,read_put]
  have r144_5 : s144.regs.get? .x5 = some (w (packetSize row)) := by
    simp (disch := decide) only [s144,s140,s136,s132,s130,assign,phase,read_put_other,read_put]
  have p144 := run144 h f144.toFrame (read_put _ _ _) r144_7 r144_5
  let s148 := assign g s144 148 .x28 (w val - w (packetSize row))
  have f148 : Current g d s148 := f144.assignAt _ _ _ (by decide) (by decide)
  have x : s148.regs.get? .x7 = some (w val) := by
    simp (disch := decide) only [s148,s144,phase,assign,read_put_other,read_put]
  have y : s148.regs.get? .x5 = some (w (packetSize row)) := by
    simp (disch := decide) only [s148,s144,s140,s136,phase,assign,read_put_other,read_put]
  have test : (w (packetSize row)).toNat ≤ (w val).toNat ↔ ¬ readWord d (flight g.a.q) < packetSize row := by
    rw [wn (Registered.sizeBound _),wn (n := val) (readBound _ _)];unfold val;omega
  by_cases lt : readWord d (flight g.a.q) < packetSize row
  · rw [if_pos lt]
    have last := run148Fall h f148.toFrame (read_put _ _ _) x y (fun e => test.mp e lt)
    refine ⟨_,p128.append (p130.append (p132.append (p136.append (p140.append (p144.append (last)))))),⟨⟨f148.goTo 152,?_,?_,?_⟩,?_⟩,?_,read_put _ _ _⟩
    all_goals simp (disch := decide) only [hop,go,s148,s144,s140,s136,s132,s130,assign,phase,read_put_other,read_put,
      f.base,f.space,f.statePtr,f.idx,val]
  · rw [if_neg lt]
    have last := run148Taken h f148.toFrame (read_put _ _ _) x y (test.mpr lt)
    refine ⟨_,p128.append (p130.append (p132.append (p136.append (p140.append (p144.append (last)))))),⟨⟨f148.hopTo 152 154,?_,?_,?_⟩,?_⟩,?_,read_put _ _ _⟩
    all_goals simp (disch := decide) only [hop,go,s148,s144,s140,s136,s132,s130,assign,phase,read_put_other,read_put,
      f.base,f.space,f.statePtr,f.idx,val]


end Quic.DropSpaceRecords.RISCV64
