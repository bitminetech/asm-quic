import Proofs.QuicStreamDropBridge
import Proofs.QuicStreamDropRISCV64Prepare

noncomputable section
namespace Quic.StreamDrop.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamDrop.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.Put24.Contract (direct_target_after_slide)
open Quic.HeapFree (allocatedBlock)

structure Behavior (a : Invocation) (r : RAMMachine) (es : List Event) : Prop where
  loop : ∃ tail effects final u, es = startTrace (buffers a) ++ tail ∧
    LoopResult a.input.heap a.input.offsets u r tail effects final
  checked : Checked (CallSafe a) (buffers a).entry (buffers a).heapEntry es a.initial r
  scope : ∀ e ∈ es, eventAllowed .linuxRV (buffers a) e
  bound : es.length ≤ 32 + 2424 * a.input.offsets.length

theorem witness {l : Load .linuxRV} {a : Invocation} (entry : Loaded l a) :
    ∃ es r, Behavior a r es := by
  let p := buffers a
  have geo : Geometry .linuxRV p := entry.geometry

  obtain ⟨u,path,atLoop,ctl,view⟩ := prologue entry
  rw [← buffer_entry entry] at path
  obtain ⟨r,tail,effects,final,result⟩ :=
    execute_loop entry ctl atLoop a.input.heap a.input.stream a.input.chain view
  have sites : Sites p (startTrace p) [0,2,4,8,10,12] := rfl
  have start := Checked.noCalls path (sites_away geo sites (by decide)) result.run.head
  refine ⟨_,r,⟨⟨tail,effects,final,u,rfl,result⟩,start.append result.run,?_,?_⟩⟩
  · intro ev hit
    exact (List.mem_append.mp hit).elim (prologue_scope geo ev) (result.allowedEvents ev)
  · rw [List.length_append]
    change 6 + tail.length ≤ _
    have bound := result.bound
    omega

end Quic.StreamDrop.RISCV64
