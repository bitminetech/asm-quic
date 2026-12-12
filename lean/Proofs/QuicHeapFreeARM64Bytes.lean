import Proofs.QuicHeapFreeARM64Memory
import Proofs.QuicHeapFreeBaseline
import Proofs.QuicHeapAllocARM64Bytes

namespace Quic.HeapFree.ARM64

open Arm64 Quic.Baseline Registered
open Quic.HeapAlloc (Bytes Write Heap writes_frame)

private def allocBuffers (p : Buffers) : Quic.HeapAlloc.Registered.Buffers :=
  ⟨p.entry, p.state, p.offset, p.offset, p.stack, p.continuation, p.extent⟩

def relocate (p : Buffers) (w : Write) : Write :=
  { w with offset := p.state.toNat + w.offset }

def absoluteWrites (p : Buffers) (ws : List Write) (mem : Bytes) : Bytes :=
  applyWrites (ws.map (relocate p)) mem

theorem restrict_absolute (p : Buffers) (ws : List Write) (mem : Bytes) :
    stateBytes (absoluteWrites p ws mem) p = applyWrites ws (stateBytes mem p) :=
  Quic.HeapAlloc.Registered.relocate_writes mem (allocBuffers p) ws

theorem absolute_result {p : Buffers} {mem : Bytes} (heap : Heap (stateBytes mem p) p.extent) :
    absoluteWrites p (writes heap (offsetWord mem p)) mem = outputBytes mem p heap := by
  funext address
  unfold outputBytes
  split
  · rename_i inside
    have atState := congrFun (restrict_absolute p (writes heap (offsetWord mem p)) mem)
      (address - p.state.toNat)
    unfold stateBytes at atState
    rwa [Nat.add_sub_of_le inside.1] at atState
  · rename_i outside
    unfold absoluteWrites applyWrites
    apply writes_frame
    intro w member
    obtain ⟨rel, effect, rfl⟩ := List.mem_map.mp member
    have fits := writes_fit heap rel effect
    dsimp only [relocate]
    omega

theorem store64_bytes {p : Buffers} {m : Memory} (scope : RAM p m)
    {d value : Nat} (fit : d + 8 ≤ p.extent) (vok : value < 2^64) :
    bytes (m.write64 (ptr p d) (BitVec.ofNat 64 value)) = absoluteWrites p [⟨d, 8, value⟩] (bytes m) :=
  Quic.HeapAlloc.ARM64.state_write64_word (p := allocBuffers p) m d value
    (scope.leases.valid p.stateRegion (by simp)) fit vok

theorem store32_bytes {p : Buffers} {m : Memory} (scope : RAM p m)
    {d value : Nat} (fit : d + 4 ≤ p.extent) (vok : value < 2^32) :
    bytes (m.write32 (ptr p d) (BitVec.ofNat 32 value)) = absoluteWrites p [⟨d, 4, value⟩] (bytes m) :=
  Quic.HeapAlloc.ARM64.state_write32_word (p := allocBuffers p) m d value
    (scope.leases.valid p.stateRegion (by simp)) fit vok

theorem absolute_append (p : Buffers) (first rest : List Write) (m : Bytes) :
    absoluteWrites p (first ++ rest) m = absoluteWrites p rest (absoluteWrites p first m) := by
  simp [absoluteWrites, applyWrites, List.foldl_append]

end Quic.HeapFree.ARM64
