import Proofs.QuicConnFreeRISCV64Descriptor
import Expected.QuicConnFreeRISCV64Complete
import Proofs.QuicHeapFreeRISCV64
import Proofs.RISCV64Resident
import Proofs.QuicConnFreeRISCV64Fetch

noncomputable section
namespace Quic.ConnFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.ConnFree.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}
variable {m : Bytes} {off i : Nat}
open Quic.StreamFree (shape)
open Quic.HeapAlloc (Heap)

theorem inspect (e : Loaded load a) (r : Ready a .inspect m s)
    (read : RingRead a.input.layout (buffers a).extent a.input.fields m) :
    ∃ t, Runs a (ringTest (buffers a) a.input.layout ++
        if a.input.fields.ring = 0 then []
        else historyTest (buffers a) a.input.layout a.input.fields.descriptor) s t ∧
      Ready a (sentBranch a.input.fields) m t := by
  obtain ⟨u,r0,c0,p0,ring⟩ := load_ring e r.control r.pc read.ring
  obtain ⟨v,r1,c1,ring1,p1⟩ := test_ring e c0 ring p0
  have beginPath := r0.append r1
  rw [List.take_append_drop] at beginPath
  unfold sentBranch
  by_cases empty : a.input.fields.ring = 0
  · rw [if_pos empty] at p1
    rw [if_pos empty,if_pos empty,List.append_nil]
    exact ⟨v,beginPath,c1,p1,ring1.1⟩
  rw [if_neg empty] at p1
  rw [if_neg empty,if_neg empty]
  obtain ⟨cap,history,fit,align⟩ := read.present empty
  obtain ⟨w,r2,c2,p2,ring2,value⟩ := load_capacity e c1 p1 ring1 cap
  obtain ⟨x,r3,c3,p3,ring3,arg⟩ := descriptor e c2 p2 ring2 value fit align history
  have small : a.input.fields.history < 2^64 := by
    rw [← history]; exact Quic.StreamDropRx.readLE_bound _ _ _
  obtain ⟨t,r4,ctl,ring4,ptr,pc⟩ := test_history e c3 ring3 p3 arg small
  have tail : Runs a (historyTest (buffers a) a.input.layout a.input.fields.descriptor) v t :=
    r2.append (r3.append r4)
  refine ⟨t,beginPath.append tail,?_⟩
  by_cases none : a.input.fields.history = 0
  · rw [if_pos none] at pc ⊢
    exact ⟨ctl,pc,ring4⟩
  · rw [if_neg none] at pc ⊢
    exact ⟨ctl,pc,ring4,ptr,small⟩

end Quic.ConnFree.RISCV64
