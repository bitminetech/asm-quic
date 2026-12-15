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

theorem compareSpace (h : Grants g) (f : Seen g i d m) (pc : At g m 88) :
    ∃ t, Chain g m (selectRows g.key) t ∧ Seen g i d t ∧
      At g t (if packetSpace (info d g.a.r i) = g.a.q.space then 100 else 40) := by
  let row := info d g.a.r i
  have mask : (w row >>> (16 : Nat)) &&& 255 = w (packetSpace row) :=
    Registered.spaceMask (readBound _ _)
  have p88 := run88 h f.toFrame pc f.row
  let s92 := assign g m 92 .x5 (w row >>> (16 : Nat))
  have f92 : Current g d s92 := f.assignAt _ _ _ (by decide) (by decide)
  have r92_5 : s92.regs.get? .x5 = some (w row >>> (16 : Nat)) := by
    simp (disch := decide) only [s92,assign,phase,read_put_other,read_put]
  have p92 := run92 h f92.toFrame (read_put _ _ _) r92_5
  rw [mask] at p92
  let s96 := assign g s92 96 .x5 (w (packetSpace row))
  have f96 : Current g d s96 := f92.assignAt _ _ _ (by decide) (by decide)
  have x : s96.regs.get? .x5 = some (w (packetSpace row)) := by
    simp (disch := decide) only [s96,assign,read_put_other,read_put]
  have y : s96.regs.get? .x18 = some (w g.a.q.space) := by
    simp (disch := decide) only [s96,s92,assign,phase,read_put_other,f.space]
  have test : w (packetSpace row) = w g.a.q.space ↔ packetSpace (info d g.a.r i) = g.a.q.space := by
    have := h.valid.layout.spaceBound
    rw [← BitVec.toNat_inj,wn (Registered.spaceBound _),wn (n := g.a.q.space) (by omega)]
  by_cases yes : packetSpace (info d g.a.r i) = g.a.q.space
  · rw [if_pos yes]
    have last := run96Fall h f96.toFrame (read_put _ _ _) x y (fun e => e (test.mpr yes))
    refine ⟨_,p88.append (p92.append (last)),⟨⟨⟨f96.goTo 100,?_,?_,?_⟩,?_⟩,?_,?_⟩,read_put _ _ _⟩
    all_goals simp (disch := decide) only [hop,go,s96,s92,assign,phase,read_put_other,read_put,
      f.base,f.space,f.statePtr,f.idx,f.loc,f.row]
  · rw [if_neg yes]
    have last := run96Taken h f96.toFrame (read_put _ _ _) x y (fun e => yes (test.mp e))
    refine ⟨_,p88.append (p92.append (last)),⟨⟨⟨f96.hopTo 100 40,?_,?_,?_⟩,?_⟩,?_,?_⟩,read_put _ _ _⟩
    all_goals simp (disch := decide) only [hop,go,s96,s92,assign,phase,read_put_other,read_put,
      f.base,f.space,f.statePtr,f.idx,f.loc,f.row]


end Quic.DropSpaceRecords.RISCV64
