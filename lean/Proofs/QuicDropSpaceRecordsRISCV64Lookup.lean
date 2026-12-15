import Proofs.QuicDropSpaceRecordsRISCV64Config
import Proofs.QuicDropSpaceRecordsRISCV64Space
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

theorem invokeLookup (h : Platform g) (f : Loop g i d m) (pc : At g m 52)
    (inside : i < g.a.r.count) (hr : ring d g.a.q = g.a.r) :
    ∃ t, Chain g m (lookupRows g.key ++ recordTrace g.key) t ∧ Loop g i d t ∧ At g t 66 ∧
      g.word t (slot g 120) = w (position g.a.r i) := by
  have p := run52 h.toGrants f.toFrame pc f.idx
  let first := assign g m 54 .x10 (w i)
  have ff : Current g d first := f.assignAt _ _ _ (by decide) (by decide)
  have input : first.regs.get? .x10 = some (w i) := by
    simp (disch := decide) only [first,assign,phase,read_put_other,read_put]
  have q := run54 h.toGrants ff.toFrame (read_put _ _ _) ff.sp input
  let stored := store g (phase g first 56) 14 (w i)
  let m0 := put stored .PC (spot g 56)
  have f0 : Current g d m0 := ((ff.set .nextPC (spot g 56) (by decide) (by decide)).write
    h.toGrants (i := 14) (by decide) (by decide) (w i)).set _ _ (by decide) (by decide)
  have f0base : m0.regs.get? .x9 = some (connection g.key) := by
    simp (disch := decide) only [m0,stored,store,wordRegs,first,assign,phase,read_put_other,f.base]
  have p56 := run56 h.toGrants f0.toFrame (read_put _ _ _) f0base
  let s58 := assign g m0 58 .x10 (connection g.key)
  have f58 : Current g d s58 := f0.assignAt _ _ _ (by decide) (by decide)
  have r58_2 : s58.regs.get? .x2 = some g.fp := by
    simp (disch := decide) only [s58,assign,phase,read_put_other,read_put,f0.sp]
  have p58 := run58 h.toGrants f58.toFrame (read_put _ _ _) r58_2
  let s60 := assign g s58 60 .x11 (slot g 112)
  have f60 : Current g d s60 := f58.assignAt _ _ _ (by decide) (by decide)
  have r60_2 : s60.regs.get? .x2 = some g.fp := by
    simp (disch := decide) only [s60,s58,assign,phase,read_put_other,read_put,f0.sp]
  have p60 := run60 h.toGrants f60.toFrame (read_put _ _ _) r60_2
  let s62 := assign g s60 62 .x12 (slot g 120)
  have f62 : Current g d s62 := f60.assignAt _ _ _ (by decide) (by decide)

  have jump := run62 h.toGrants f62.toFrame (read_put _ _ _) (h.evenChild 672 (by decide))
  let linked := put (put (put (phase g s62 66) .nextPC (g.base-672)) .x1 (spot g 66)) .PC (g.base-672)
  have cur : Current g d linked := (((f62.set .nextPC (spot g 66) (by decide) (by decide)).set
    .nextPC (g.base-672) (by decide) (by decide)).set .x1 (spot g 66) (by decide) (by decide)).set _ _ (by decide) (by decide)
  have args : RecordArgs g i d linked := by
    refine ⟨⟨⟨cur,?_,?_,?_⟩,?_⟩,inside,hr,read_put _ _ _,?_,?_,?_,?_,?_⟩
    all_goals first | exact storeAt (m := phase g first 56) h.toGrants (i := 14) (by decide) (w i) | skip
    all_goals simp (disch := decide) only [linked,s62,s60,s58,m0,stored,first,assign,phase,store,wordRegs,read_put_other,read_put,f.base,f.space,f.statePtr,f.idx]
  obtain ⟨t,run,res⟩ := args.returned h
  have before : Chain g m (lookupRows g.key) linked := p.append (q.append (p56.append (p58.append (p60.append (jump)))))
  exact ⟨t,before.append run,res⟩

end Quic.DropSpaceRecords.RISCV64
