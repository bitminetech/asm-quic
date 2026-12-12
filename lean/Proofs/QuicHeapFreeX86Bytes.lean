import Proofs.QuicHeapFreeX86Words
import Proofs.QuicHeapFreeBaseline
import Proofs.QuicHeapFreeHistory
import Proofs.QuicHeapAllocOutput

namespace Quic.HeapFree.X86_64

open X86 Quic.Baseline Registered
open Quic.HeapAlloc (Bytes Write Heap writes_frame)
open Quic.HeapAlloc.Registered (offset_nat)

private def allocBuffers (p : Buffers) : Quic.HeapAlloc.Registered.Buffers :=
  ⟨p.entry, p.state, p.offset, p.offset, p.stack, p.continuation, p.extent⟩

def relocate (p : Buffers) (w : Write) : Write :=
  {w with offset := p.state.toNat + w.offset}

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
      (address-p.state.toNat)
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

theorem absolute_append (p : Buffers) (first rest : List Write) (m : Bytes) :
    absoluteWrites p (first ++ rest) m = absoluteWrites p rest (absoluteWrites p first m) := by
  simp [absoluteWrites, applyWrites, List.foldl_append]

theorem store_bytes {p : Buffers} {m : Mem} {d value : Nat} {sz : Size}
    (l : Leases p image.length 8) (fit : d+sz.bytes ≤ p.extent)
    (positive : 0 < sz.bytes) (small : sz.bytes ≤ 8) (valFit : value < 2^64) :
    bytes (m.writeSize sz (ptr p d) (BitVec.ofNat 64 value)) =
      absoluteWrites p [⟨d, sz.bytes, value⟩] (bytes m) := by
  have valid := l.valid p.stateRegion (by simp)
  have ptrNat : (ptr p d).toNat = p.state.toNat+d := offset_nat valid fit positive
  have bound : p.state.toNat+d+sz.bytes ≤ 2^64 :=
    Nat.le_trans (by change p.state.toNat+d+sz.bytes ≤ p.state.toNat+p.extent; omega) valid
  have address : ptr p d = BitVec.ofNat 64 (p.state.toNat+d) := word_nat ptrNat
  funext q
  unfold Mem.writeSize
  rw [address, writeN_bytes _ _ _ _ small bound]
  change _ = (⟨p.state.toNat+d, sz.bytes, value⟩ : Write).apply (bytes m) q
  unfold Write.apply
  split
  · rename_i inside
    have v : (BitVec.ofNat 64 value).toNat = value :=
      (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt valFit)
    have out := toLE_shift sz.bytes (BitVec.ofNat 64 value) (q-(p.state.toNat+d)) (by omega)
    rw [v] at out
    exact out.symm
  · rename_i outside
    rfl

end Quic.HeapFree.X86_64
