import Proofs.QuicOnStreamWriteCopyMemory
import Proofs.QuicHeapAllocRebuild
import Proofs.QuicStreamDropReference

namespace Quic.OnStreamWrite.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)

variable {p : Profile} {b : Buffers} {x : Input} {m : Bytes}
set_option maxHeartbeats 600000

def tailPtr (b : Buffers) (x : Input) := b.state + BitVec.ofNat 64 x.tail

structure QueueFields (b : Buffers) (x : Input) : Prop where
  head : Field b (streamPtr b x + 72) (x.slot+72)
  tail : Field b (streamPtr b x + 80) (x.slot+80)
  base : Field b (streamPtr b x + 88) (x.slot+88)
  total : Field b (streamPtr b x + 96) (x.slot+96)
  last : x.tail ≠ 0 → Field b (tailPtr b x) x.tail ∧ x.slot + 352 ≤ x.tail
  small : x.chunk < 2^64
  tailBound : x.tail < 2^64
  written : x.written + x.count < 2^64
  readTail : readLE x.copied (x.slot+80) 8 = x.tail
  readWritten : readLE x.copied (x.slot+96) 8 = x.written

theorem before_chunk (x : Input) (i : Nat) (hi : i < x.chunk) :
    x.copied i = x.allocation.after x.arena i := by
  unfold Input.copied
  refine (if_neg (fun h => (by omega : ¬ x.chunk + 16 ≤ i) h.1)).trans ?_
  unfold Input.initialized
  exact (if_neg (by dsimp only;omega)).trans (if_neg (by dsimp only;omega))

theorem copied_field {heap : Heap x.arena x.extent} (owner : Owner x heap) (room : Space x)
    (d : Nat) (fit : d + 8 ≤ 352) :
    readLE x.copied (x.slot + d) 8 = readLE x.arena (x.slot + d) 8 := by
  apply StreamDropRx.readLE_agree
  intro i hi
  have beyond := room.beyond
  have lo := owner.slot.outsideFixed
  have bound : x.slot + 352 ≤ heap.start := owner.slot.beforeHeap
  have eq : x.allocation.after x.arena (x.slot+d+i) = x.arena (x.slot+d+i) := by
    cases sel : select x.arena (blockBytes heap.top) (16+x.count) with
    | none =>
      have zero : x.chunk = 0 := by simp [Input.chunk,Input.allocation,result,heap.size,sel]
      omega
    | some val =>
      obtain ⟨w,k,o⟩ := val
      exact Carve.unchanged heap sel (by omega) (by omega)
  exact (before_chunk x _ (by omega)).trans eq

theorem Agrees.queueFields (a : Agrees b m x) (g : Geometry p b) (nz : x.offset ≠ 0)
    (room : Space x) (fits : x.Fits) : QueueFields b x := by
  obtain ⟨heap,owner⟩ := a.valid.owner nz
  obtain ⟨size,align⟩ := a.slot nz
  have field (d : Nat) (fit : d+8 ≤ 352) (al : d%8 = 0) :
      Field b (streamPtr b x + BitVec.ofNat 64 d) (x.slot+d) := by
    apply g.field _ (by omega) (by omega)
    rw [streamPtr,Input.slot,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_assoc]
  refine ⟨field 72 (by decide) (by decide),field 80 (by decide) (by decide),
    field 88 (by decide) (by decide),field 96 (by decide) (by decide),?_,?_,
    StreamDropRx.readLE_bound _ _ 8,?_,copied_field owner room 80 (by decide),
    copied_field owner room 96 (by decide)⟩
  · intro tail
    have mem : x.tail ∈ x.tx := by
      rw [owner.tail] at tail ⊢
      cases eq : x.tx.getLast? with
      | none => rw [eq] at tail;exact False.elim (tail rfl)
      | some v => exact List.mem_of_getLast? eq
    obtain ⟨_,span,even⟩ := StreamDrop.chain_payload_bounds owner.send mem
    obtain ⟨block,hit⟩ := owner.send.allocated x.tail mem
    have pos := (HeapFree.allocatedBlock_spec hit).2.2
    have bound : x.slot + 352 ≤ heap.start := owner.slot.beforeHeap
    exact ⟨g.field rfl (by rw [a.extent]; exact span) even,by unfold HeapFree.payloadOffset at pos;omega⟩
  · have bound : b.state.toNat + b.extent ≤ 2^64 := g.state
    have := room.fits
    have := a.extent
    omega
  · have := fits.1
    unfold StreamRead.streamLimit at this
    omega

def withHead (x : Input) := (Write.mk (x.slot+72) 8 x.chunk).apply x.copied
def withTail (x : Input) := (Write.mk (x.slot+80) 8 x.chunk).apply x.linked

theorem other_word (m : Bytes) {i j : Nat} (w : Nat) (diff : i+8 ≤ j ∨ j+8 ≤ i) :
    readLE ((Write.mk i 8 w).apply m) j 8 = readLE m j 8 := by
  apply StreamDropRx.readLE_agree
  intro k hk
  exact if_neg (by dsimp only;omega)

theorem QueueFields.headTotal (q : QueueFields b x) :
    readLE (withHead x) (x.slot+96) 8 = x.written :=
  (other_word _ _ (by omega)).trans q.readWritten

theorem QueueFields.tailTotal (q : QueueFields b x) :
    readLE (withTail x) (x.slot+96) 8 = x.written := by
  rw [withTail,other_word _ _ (by omega),Input.linked]
  split
  · rw [other_word _ _ (by omega)]
    exact q.headTotal
  · rename_i nonzero
    have := (q.last nonzero).2
    rw [other_word _ _ (by omega)]
    exact q.readWritten

end Quic.OnStreamWrite.Registered
