import Proofs.QuicFramesOutRISCV64PendingEntry
import Proofs.QuicFramesOutPendingTrace
import Proofs.QuicAppPendingRISCV64Equal

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {n : Nat}

open Quic.Expected.AppPending.Baseline (returnPC publicInputs)
open Quic.Expected.AppPending (read64)


variable {t : RAMMachine}

theorem pendingUnique {v : RAMMachine} (h : pendingRaw a s t) (k : pendingRaw a s v) : t = v := by
  obtain ⟨_,left⟩ := h
  obtain ⟨_,right⟩ := k
  exact (Quic.AppPending.RISCV64.uniqueExecution left right).2

noncomputable def queryTrace (a : Invocation) :=
  pendingTrace (Quic.Expected.AppPending.RISCV64.registered) (pendingKey .linuxRV a.b (resume a.b .pending) (fun v => mappedBytes (mapping a a.initial) v 8))

theorem queryBound (a : Invocation) :
    (queryTrace a).length ≤ 32*a.b.slots.length + 29 := by
  have bound := pendingTraceBound (Quic.AppPending.RISCV64.linux_equal)
    (pendingKey .linuxRV a.b (resume a.b .pending) (fun v => mappedBytes (mapping a a.initial) v 8))
  apply Nat.le_trans bound
  change Quic.Expected.AppPending.Baseline.stepBound .linuxRV
    (a.b.slots.map pendingIndex).length ≤ _
  rw [List.length_map]
  exact Nat.le_refl _

structure PendingEvidence (a : Invocation) (z : PendingImage a) (s t : RAMMachine) : Prop where
  abi : (Quic.Expected.AppPending.RISCV64.registered).abi (queryLoad a) (queryMachine z s) (queryMachine z t)
  permissions : (Quic.Expected.AppPending.RISCV64.registered).permissions (queryMachine z s) (queryMachine z t)
  frame : ∀ v, ¬ (pendingArgs .linuxRV a.b).outputRegion.Contains v →
    (mappedRead a.physical t) v = (mappedRead a.physical s) v
  value : read64 (mappedRead a.physical t) (scratchAt .linuxRV a.b 16) = pendingValue a.b (bytes a a.initial)
  mem : t.mem = (patchWord s (a.physical (scratchAt .linuxRV a.b 16)) (pendingValue a.b (bytes a a.initial))).mem

theorem AtPending.run (h : AtPending a s) (e : Loaded l a) (z : PendingImage a)
    (rest : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b (pendingChildren a rest)
      [.nested .pending (.inl (queryTrace a))] s t ∧ PendingEvidence a z s t := by
  have entry := h.entry e z
  have key := h.key e z
  obtain ⟨after,run,abi,_,perm,frame,scope,value⟩ :=
    pendingRun (cpu := Quic.Expected.AppPending.RISCV64.registered) (Quic.AppPending.RISCV64.linux_equal) (l := queryLoad a)
      (args := pendingArgs .linuxRV a.b) (indices := a.b.slots.map pendingIndex)
      (s := (queryMachine z s)) entry key rfl
  obtain ⟨platform,t⟩ := after
  change (queryMachine z s).platform = platform at perm
  subst platform
  have patch := Quic.AppPending.RISCV64.registered_physical entry
    (t := queryMachine z t) run
  have result := pendingValueEq (p := .linuxRV) (r := resume a.b .pending) e.fields (bytes a a.initial)
    (mem := (mappedRead a.physical s)) (base := (queryLoad a).actualEntry) (stop := returnPC (queryLoad a))
    (sp := Quic.Expected.AppPending.RISCV64.wordReg (queryMachine z s).cpu .x2) key
  have raw : pendingRaw a s t := ⟨queryTrace a,run.2⟩
  refine ⟨t,?_,abi,rfl,frame,value.trans result,?_⟩
  · refine Route.call .pending (Call.pending.present .linuxRV) h.pc raw ?_
      (fun _ right => pendingUnique raw right)
    exact ⟨z,_,_,entry,run,scope⟩
  · rw [← result]
    exact patch

end Quic.FramesOut.RISCV64
