import Proofs.QuicTPReadARM64Epilogue
import Proofs.QuicTPReadARM64Engine

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

def failureLog (c : Children Arm64.State) (p : Profile) (b : Buffers) : List (Observation c.Log) :=
  .step (errorEvent b) :: (restoreLog p b).map Observation.step

theorem failure {cur : Address} {wire : Wire} {q : Pending} (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 1204 cur wire q) :
    ∃ t, Route engine os.profile a.b c (failureLog c os.profile a.b) s t ∧
      restores a t ∧ reg t 0 = 8 ∧
      (∀ v : Address, ¬ (a.b.scratch os.profile).Contains v →
        bytes t.mem v.toNat = bytes a.initial.mem v.toNat) ∧
      ∀ i < extent, view (bytes t.mem) a.b.connection i = view (bytes a.initial.mem) a.b.connection i := by
  obtain ⟨u,r,ready,code,mem⟩ := failStatus e h c
  obtain ⟨t,path,restores,status,same⟩ := epilogue e ready c code
  refine ⟨t,.append r path,restores,status,?_⟩
  rw [same,mem]
  exact ⟨h.mem.words.outside,h.mem.record e.geometry⟩

def emptyLog (c : Children Arm64.State) (p : Profile) (b : Buffers) : List (Observation c.Log) :=
  (.step (firstEvent b) :: (initLog p b).map Observation.step) ++
    (guardLog b).map Observation.step ++
    (initialLog b).map Observation.step ++ failureLog c p b

theorem emptyRun (e : Loaded l a) (empty : a.b.start = a.b.stop) (c : Children Arm64.State) :
    ∃ t, Route engine os.profile a.b c (emptyLog c os.profile a.b) a.initial t ∧
      First engine os.profile a.b c a.initial t ∧
      (∀ u, First engine os.profile a.b c a.initial u → t = u) ∧
      restores a t ∧ reg t 0 = 8 ∧
      (∀ v : Address, ¬ (a.b.scratch os.profile).Contains v →
        bytes t.mem v.toNat = bytes a.initial.mem v.toNat) ∧
      outcome (view (bytes a.initial.mem) a.b.connection) (view (bytes t.mem) a.b.connection)
        (incomingWire a.b (bytes a.initial.mem)) 8 := by
  have wire : incomingWire a.b (bytes a.initial.mem) = [] := by
    simp [incomingWire,octets,Buffers.input,empty]
  obtain ⟨s0,r0,h0⟩ := loopStart e c
  rw [wire] at h0
  obtain ⟨s1,r1,h1⟩ := loopGuard e h0 c
  change LoopAt a s1 1076 a.b.start [] {} at h1
  obtain ⟨s2,r2,h2⟩ := initialGuard e h1 c
  change LoopAt a s2 1204 a.b.start [] {} at h2
  obtain ⟨t,r3,abi,code,kept,eq⟩ := failure e c h2
  have run : Route engine os.profile a.b c (emptyLog c os.profile a.b) a.initial t :=
    .append (.append (.append r0 r1) r2) r3
  obtain ⟨first,unique⟩ := run.complete e.geometry.separate deterministic (congrArg some abi.1)
  refine ⟨t,run,first,unique,abi,code,kept,?_⟩
  rw [wire]
  exact ⟨rfl,eq⟩

theorem emptyTrace {d : Invocation os} {k : Load os.profile}
    (e : Loaded l a) (f : Loaded k d) (empty : a.b.start = a.b.stop)
    (layoutEq : a.b = d.b) (c : Children Arm64.State) :
    ∃ log t u, Route engine os.profile a.b c log a.initial t ∧
      Route engine os.profile d.b c log d.initial u ∧
      reg t 0 = 8 ∧ reg u 0 = 8 := by
  obtain ⟨t,r,_,_,_,status,_⟩ := emptyRun e empty c
  obtain ⟨u,r',_,_,_,status',_⟩ := emptyRun f (by rw [← layoutEq];exact empty) c
  refine ⟨_,t,u,r,?_,status,status'⟩
  rw [layoutEq]
  exact r'

end Quic.TPRead.ARM64
