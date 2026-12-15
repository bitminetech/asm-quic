import Proofs.QuicDropSpaceRecordsRISCV64Config
import Proofs.QuicDropSpaceRecordsRISCV64Space
import Proofs.QuicDropSpaceRecordsRISCV64FinalOps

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

theorem invokeSpace (h : Platform g) (f : Config g d m) (pc : At g m 164)
    :
    ∃ t, Chain g m (spaceRows g.key ++ spaceTrace g.key) t ∧ Config g d t ∧ At g t 176 ∧
      g.word t (slot g 120) = w (spaceOffset g.a.q.space) := by
  have p := run164 h.toGrants f.toFrame pc f.space
  let first := assign g m 166 .x11 (w g.a.q.space)
  have ff : Current g d first := f.assignAt _ _ _ (by decide) (by decide)
  have input : first.regs.get? .x11 = some (w g.a.q.space) := by
    simp (disch := decide) only [first,assign,phase,read_put_other,read_put]
  have q := run166 h.toGrants ff.toFrame (read_put _ _ _) ff.sp input
  let stored := store g (phase g first 168) 14 (w g.a.q.space)
  let m0 := put stored .PC (spot g 168)
  have f0 : Current g d m0 := ((ff.set .nextPC (spot g 168) (by decide) (by decide)).write
    h.toGrants (i := 14) (by decide) (by decide) (w g.a.q.space)).set _ _ (by decide) (by decide)
  have p168 := run168 h.toGrants f0.toFrame (read_put _ _ _) f0.sp
  let s170 := assign g m0 170 .x10 (slot g 112)
  have f170 : Current g d s170 := f0.assignAt _ _ _ (by decide) (by decide)
  have r170_2 : s170.regs.get? .x2 = some g.fp := by
    simp (disch := decide) only [s170,assign,phase,read_put_other,read_put,f0.sp]
  have p170 := run170 h.toGrants f170.toFrame (read_put _ _ _) r170_2
  let s172 := assign g s170 172 .x11 (slot g 120)
  have f172 : Current g d s172 := f170.assignAt _ _ _ (by decide) (by decide)

  have jump := run172 h.toGrants f172.toFrame (read_put _ _ _) (h.evenChild 2544 (by decide))
  let linked := put (put (put (phase g s172 176) .nextPC (g.base-2544)) .x1 (spot g 176)) .PC (g.base-2544)
  have cur : Current g d linked := (((f172.set .nextPC (spot g 176) (by decide) (by decide)).set
    .nextPC (g.base-2544) (by decide) (by decide)).set .x1 (spot g 176) (by decide) (by decide)).set _ _ (by decide) (by decide)
  have args : SpaceArgs g d linked := by
    refine ⟨⟨cur,?_,?_,?_⟩,read_put _ _ _,?_,?_,?_,?_⟩
    all_goals first | exact storeAt (m := phase g first 168) h.toGrants (i := 14) (by decide) (w g.a.q.space) | skip
    all_goals simp (disch := decide) only [linked,s172,s170,m0,stored,first,assign,phase,store,wordRegs,read_put_other,read_put,f.base,f.space,f.statePtr]
  obtain ⟨t,run,res⟩ := args.returned h
  have before : Chain g m (spaceRows g.key) linked := p.append (q.append (p168.append (p170.append (jump))))
  exact ⟨t,before.append run,res⟩

end Quic.DropSpaceRecords.RISCV64
