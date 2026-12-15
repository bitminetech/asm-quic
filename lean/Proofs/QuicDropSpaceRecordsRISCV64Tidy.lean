import Proofs.QuicDropSpaceRecordsRISCV64Config
import Proofs.QuicDropSpaceRecordsRISCV64RingResult
import Proofs.QuicDropSpaceRecordsRISCV64Turn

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

theorem invokeTidy (grant : Platform g) (f : Config g (doneData g) m)
    (pos : 0 < g.a.r.count) (pc : At g m 196) :
    ∃ t, Chain g m (tidyRows g.key ++ tidyTrace g.key) t ∧ Current g (resultData g) t ∧ At g t 214 := by
  have h := grant.toGrants
  have hr : ring (doneData g) g.a.q = g.a.r := (completeRing h.valid.layout g.a.data).trans h.valid.ring
  have off : connection g.key+2047+145 = connection g.key+2192 := by simp [BitVec.add_assoc]
  have metadata : connection g.key+2047+153 = connection g.key+2200 := by simp [BitVec.add_assoc]
  have ptr : w g.a.r.records+g.out = outAt g g.a.r.records := by rw [BitVec.add_comm];rfl
  obtain ⟨perm,al⟩ := h.header (j := 2192) (by decide) (by decide)
  have p196 := run196 h f.toFrame pc f.base
  let s200 := assign g m 200 .x31 (connection g.key+2047)
  have f200 : Current g (doneData g) s200 := f.assignAt _ _ _ (by decide) (by decide)
  have r200_31 : s200.regs.get? .x31 = some (connection g.key+2047) := by
    simp (disch := decide) only [s200,assign,phase,read_put_other,read_put]
  have p200 := run200 h f200.toFrame (read_put _ _ _) r200_31 ⟨rfl,.inl (by rw [off];exact perm)⟩ (by rw [off];exact al)
  rw [off,f200.records h hr] at p200
  let s204 := assign g s200 204 .x11 (w g.a.r.records)
  have f204 : Current g (doneData g) s204 := f200.assignAt _ _ _ (by decide) (by decide)
  have r204_31 : s204.regs.get? .x31 = some (connection g.key+2047) := by
    simp (disch := decide) only [s204,s200,assign,phase,read_put_other,read_put]
  have p204 := run204 h f204.toFrame (read_put _ _ _) r204_31
  rw [metadata] at p204
  let s208 := assign g s204 208 .x10 (connection g.key+2200)
  have f208 : Current g (doneData g) s208 := f204.assignAt _ _ _ (by decide) (by decide)
  have r208_11 : s208.regs.get? .x11 = some (w g.a.r.records) := by
    simp (disch := decide) only [s208,s204,s200,assign,phase,read_put_other,read_put]
  have r208_25 : s208.regs.get? .x25 = some g.out := by
    simp (disch := decide) only [s208,s204,s200,assign,phase,read_put_other,read_put,f.statePtr]
  have p208 := run208 h f208.toFrame (read_put _ _ _) r208_11 r208_25
  rw [ptr] at p208
  let s210 := assign g s208 210 .x11 (outAt g g.a.r.records)
  have f210 : Current g (doneData g) s210 := f208.assignAt _ _ _ (by decide) (by decide)
  have jump := run210 h f210.toFrame (read_put _ _ _) (h.evenChild 48 (by decide))
  let linked := put (put (put (phase g s210 214) .nextPC (g.base-48)) .x1 (spot g 214)) .PC (g.base-48)
  have cur : Current g (doneData g) linked := (((f210.set .nextPC (spot g 214) (by decide) (by decide)).set
    .nextPC (g.base-48) (by decide) (by decide)).set .x1 (spot g 214) (by decide) (by decide)).set _ _ (by decide) (by decide)
  have args : Last g linked := by
    refine ⟨⟨cur,?_,?_,?_⟩,pos,read_put _ _ _,?_,?_,?_⟩
    all_goals simp (disch := decide) only [linked,s210,s208,s204,s200,assign,phase,read_put_other,read_put,f.base,f.space,f.statePtr]
  obtain ⟨t,run,res⟩ := args.returned grant
  have before : Chain g m (tidyRows g.key) linked := p196.append (p200.append (p204.append (p208.append (jump))))
  exact ⟨t,before.append run,res⟩

theorem tidyOrEmpty (h : Platform g) (f : Config g (doneData g) m)
    (pc : At g m (if g.a.r.count = 0 then 214 else 196)) :
    ∃ t, Chain g m (if g.a.r.count = 0 then [] else tidyRows g.key ++ tidyTrace g.key) t ∧
      Current g (resultData g) t ∧ At g t 214 := by
  by_cases empty : g.a.r.count = 0
  · rw [if_pos empty] at pc ⊢
    have data : resultData g = doneData g := by simp [resultData,tidy,empty]
    rw [data]
    exact ⟨m,.done _,f.toCurrent,pc⟩
  · rw [if_neg empty] at pc ⊢
    exact invokeTidy h f (by omega) pc

structure Exit (g : Guest) (m : RAMMachine) : Prop extends Current g (resultData g) m where
  pc : At g m 216
  status : m.regs.get? .x10 = some 0

theorem lastSteps (h : Platform g) (f : Ready g g.a.r.count (progress g.a.data g.a.q g.a.r g.a.r.count) m) :
    ∃ t, Chain g m (lastRows g.key) t ∧ Exit g t := by
  have hr := (progressRing h.valid.layout g.a.data (i := g.a.r.count) (Nat.le_refl _)).trans h.valid.ring
  obtain ⟨a,guard,loop,ip⟩ := tested h.toGrants f hr (Nat.le_refl _)
  rw [if_pos (Nat.le_refl _)] at ip
  obtain ⟨b,find,conf,loc,val⟩ := invokeSpace h loop.toConfig ip
  obtain ⟨u,clear,next,whereAt⟩ := zeroOutstanding h.toGrants conf loc val
  obtain ⟨v,tidied,cur,ret⟩ := tidyOrEmpty h next whereAt
  have p := run214 h.toGrants cur.toFrame ret
  refine ⟨_,guard.append (find.append (clear.append (tidied.append p))),
    ⟨cur.assignAt _ _ _ (by decide) (by decide),read_put _ _ _,?_⟩⟩
  simp (disch := decide) only [assign,read_put_other,read_put]

end Quic.DropSpaceRecords.RISCV64
