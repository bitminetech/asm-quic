import Proofs.QuicDropSpaceRecordsRISCV64Config
import Proofs.QuicDropSpaceRecordsRISCV64InitialOps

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

theorem tested (h : Grants g) (f : Ready g i d m) (hr : ring d g.a.q = g.a.r)
    (hi : i ≤ g.a.r.count) :
    ∃ t, Chain g m (guardRows g.key) t ∧ Loop g i d t ∧ At g t (if g.a.r.count ≤ i then 164 else 52) := by
  let a := assign g m 44 .x31 (connection g.key+2047)
  have p := run40 h f.toFrame f.pc f.base
  have fa : Current g d a := f.toCurrent.assignAt _ _ _ (by decide) (by decide)
  have loc : a.regs.get? .x31 = some (connection g.key+2047) := by
    simp (disch := decide) only [a,assign,read_put_other,read_put]
  have off : connection g.key+2047+169 = connection g.key+2216 := by simp [BitVec.add_assoc]
  obtain ⟨perm,al⟩ := h.header (j := 2216) (by decide) (by decide)
  have q := run44 h fa.toFrame (read_put _ _ _) loc
    ⟨rfl,.inl (by rw [off];exact perm)⟩ (by rw [off];exact al)
  rw [off,fa.count h hr] at q
  let b := assign g a 48 .x5 (w g.a.r.count)
  have fb : Current g d b := fa.assignAt _ _ _ (by decide) (by decide)
  have size : b.regs.get? .x5 = some (w g.a.r.count) := by
    simp (disch := decide) only [b,assign,read_put_other,read_put]
  have idx : b.regs.get? .x19 = some (w i) := by
    simp (disch := decide) only [b,a,assign,phase,read_put_other,f.idx]
  have small := h.valid.small.2.2
  have test : (w g.a.r.count).toNat ≤ (w i).toNat ↔ g.a.r.count ≤ i := by
    rw [wn small,wn (n := i) (by omega)]
  by_cases full : g.a.r.count ≤ i
  · rw [if_pos full]
    have r := run48Taken h fb.toFrame (read_put _ _ _) idx size (test.mpr full)
    refine ⟨_,p.append (q.append r),⟨⟨fb.hopTo 52 164,?_,?_,?_⟩,?_⟩,read_put _ _ _⟩
    all_goals simp (disch := decide) only [hop,go,b,a,assign,phase,read_put_other,f.base,f.space,f.statePtr,f.idx]
  · rw [if_neg full]
    have r := run48Fall h fb.toFrame (read_put _ _ _) idx size (fun e => full (test.mp e))
    refine ⟨_,p.append (q.append r),⟨⟨fb.goTo 52,?_,?_,?_⟩,?_⟩,read_put _ _ _⟩
    all_goals simp (disch := decide) only [go,b,a,assign,phase,read_put_other,f.base,f.space,f.statePtr,f.idx]


end Quic.DropSpaceRecords.RISCV64
