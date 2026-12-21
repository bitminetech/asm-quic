import Proofs.QuicFramesOutARM64PendingEntry
import Proofs.QuicFramesOutPendingTrace
import Proofs.QuicAppPendingARM64Equal

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {n : Nat}

open Quic.Expected.AppPending.Baseline (returnPC publicInputs)
open Quic.Expected.AppPending (read64)


variable {t : Arm64.State}

theorem pendingUnique {v : Arm64.State} (h : pendingRaw a s t) (k : pendingRaw a s v) : t = v := by
  obtain ⟨_,left⟩ := h
  obtain ⟨_,right⟩ := k
  exact (Quic.AppPending.ARM64.uniqueExecution left right).2

noncomputable def queryTrace (a : Invocation os) :=
  pendingTrace (Quic.Expected.AppPending.ARM64.registered (pendingOS os)) (pendingKey os.profile a.b (resume a.b .pending) (a.initial.mem.read64))

theorem queryBound (a : Invocation os) :
    (queryTrace a).length ≤ 32*a.b.slots.length + 29 := by
  have bound := pendingTraceBound (Quic.AppPending.ARM64.registered_equal (pendingOS os))
    (pendingKey os.profile a.b (resume a.b .pending) (a.initial.mem.read64))
  apply Nat.le_trans bound
  change Quic.Expected.AppPending.Baseline.stepBound (pendingOS os).profile
    (a.b.slots.map pendingIndex).length ≤ _
  rw [List.length_map]
  cases os <;> simp only [pendingOS,Quic.Expected.AppPending.ARM64.OS.profile,Quic.Expected.AppPending.Baseline.stepBound] <;> omega

structure PendingEvidence (a : Invocation os) (s t : Arm64.State) : Prop where
  abi : (Quic.Expected.AppPending.ARM64.registered (pendingOS os)).abi (queryLoad a) s t
  permissions : (Quic.Expected.AppPending.ARM64.registered (pendingOS os)).permissions s t
  frame : ∀ v, ¬ (pendingArgs os.profile a.b).outputRegion.Contains v →
    t.mem.read8 v = s.mem.read8 v
  value : read64 t.mem.read8 (scratchAt os.profile a.b 16) = pendingValue a.b (bytes a.initial.mem)
  mem : t.mem = s.mem.write64 (scratchAt os.profile a.b 16)
      (pendingValue a.b (bytes a.initial.mem))

theorem AtPending.run (h : AtPending a s) (e : Loaded l a) (z : PendingImage a)
    (rest : Children Arm64.State) :
    ∃ t, Route engine os.profile a.b (pendingChildren a rest)
      [.nested .pending (.inl (queryTrace a))] s t ∧ PendingEvidence a s t := by
  have entry := h.entry e z
  have key := h.key e
  obtain ⟨t,run,abi,_,perm,frame,scope,value⟩ :=
    pendingRun (cpu := Quic.Expected.AppPending.ARM64.registered (pendingOS os)) (Quic.AppPending.ARM64.registered_equal (pendingOS os)) (l := queryLoad a)
      (args := pendingArgs os.profile a.b) (indices := a.b.slots.map pendingIndex)
      (s := s) entry key rfl
  have result := pendingValueEq (p := os.profile) (r := resume a.b .pending) e.fields (bytes a.initial.mem)
    (mem := s.mem.read8) (base := (queryLoad a).actualEntry) (stop := returnPC (queryLoad a))
    (sp := s.sp) key
  have raw : pendingRaw a s t := ⟨queryTrace a,run⟩
  refine ⟨t,?_,abi,perm,frame,value.trans result,?_⟩
  · refine Route.call .pending (Call.pending.present os.profile) (congrArg some h.pc) raw ?_
      (fun _ right => pendingUnique raw right)
    refine ⟨_,_,entry,run,?_⟩
    cases os <;> exact scope
  · rw [← result]
    exact Quic.AppPending.ARM64.registered_physical entry run

end Quic.FramesOut.ARM64
