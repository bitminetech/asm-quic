import Proofs.QuicSegmentAddRISCV64AllocGrant
import Proofs.QuicSegmentAddRISCV64Calls
import Proofs.QuicHistoryReserveRISCV64Allocate

noncomputable section
namespace Quic.SegmentAdd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.HeapAlloc.Registered (outputBytes)
open Quic.HeapAlloc.Registered (route_valid record route decision packed)

def allocEvents (b : Buffers) (g : Gap) (info : ChoiceInfo) :=
  record true (b.allocBuffers .linuxRV) (decision (info.key (b.allocBuffers .linuxRV) g.requested) info.pick)

structure Allocated (u : Bytes) (g : Gap) (a : Invocation) (s t : RAMMachine) : Prop where
  witness : allocationWitness a s t (allocEvents a.b g (choiceInfo u g.requested))
  bound : (allocEvents a.b g (choiceInfo u g.requested)).length ≤ 1400
  memory : bytes a t = outputBytes (bytes a s) (a.b.allocBuffers .linuxRV)
  frame : ResidentFrame a.footprint s t

variable {u : Bytes} {g : Gap}

theorem allocate (e : Loaded load a) (k : AllocReady a s) (staged : Staged .linuxRV a.b (bytes a s) u g) :
    ∃ t, Allocated u g a s t := by
  have entry := alloc_entry e k staged
  have args := alloc_args e k
  obtain ⟨key,which⟩ := staged.key
  let d := allocInvocation a s
  let l := a.calls.alloc
  let b := Quic.HeapAlloc.RISCV64.buffers l.actualEntry d
  let m := bytes a s
  have bp : b = a.b.allocBuffers .linuxRV := args
  have eq : Quic.HeapAlloc.RISCV64.buffers a.b.alloc d = a.b.allocBuffers .linuxRV := by
    rw [e.located.alloc]; exact args
  obtain ⟨heap⟩ := entry.heap
  obtain ⟨t,run,ret,_,frame,_,mem⟩ :=
    (Quic.HeapAlloc.RISCV64.simulation entry).exec (route_valid heap).1 (s := s) ⟨rfl,rfl⟩
  change Quic.HeapAlloc.RISCV64.Steps l.actualEntry (record true b (route m b)) s t at run
  have v : (Region.mk l.actualEntry Quic.HeapAlloc.RISCV64.imageBytes.length).Valid :=
    entry.leases.valid _ (by simp [Quic.HeapAlloc.RISCV64.buffers,l])
  obtain ⟨scope,length⟩ := Quic.HistoryReserve.Registered.AllocTrace.scope (rv := true) heap entry.leases (Quic.HistoryReserve.RVBody.allocScope v run)
  have trace : record true b (route m b) = allocEvents a.b g (choiceInfo u g.requested) := by
    unfold route packed
    rw [bp,key,which]
    rfl
  change bytes a t = outputBytes m b at mem
  rw [bp] at mem
  refine ⟨t,⟨⟨d,rfl,rfl,eq,entry,?_,ret⟩,?_,mem,frame⟩⟩
  · rw [← trace,e.located.alloc]; exact run
  · rw [← trace]; exact length

theorem Allocated.path (e : Loaded load a) (k : AllocReady a s) (h : Allocated u g a s t) :
    Route engine .linuxRV a.b (children a) [.alloc (allocEvents a.b g (choiceInfo u g.requested))] s t :=
  alloc_route e.geometry (return_sites e.link e.located e.incoming.1)
    k.pc h.witness

end Quic.SegmentAdd.RISCV64
