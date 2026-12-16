import Proofs.QuicDetectLossTiming
import Proofs.QuicDetectLossFields

namespace Quic.DetectLoss.Registered
open Quic.Baseline (Address)
open Quic.HeapAlloc (Bytes)
open Quic.RangesAdd (readWord)

variable {p : Buffers} {m : Bytes}

def trailerPtr (p : Buffers) (r : Ring) := p.state + BitVec.ofNat 64 r.trailer
def historyPtr (p : Buffers) (r : Ring) := p.state + BitVec.ofNat 64 r.historyBase

theorem trailer_offset (r : Ring) :
    BitVec.ofNat 64 r.base + (BitVec.ofNat 64 r.capacity <<< 7) = BitVec.ofNat 64 r.trailer := by
  rw [BitVec.shiftLeft_eq_mul_twoPow,Ring.trailer,Nat.mul_comm 128,BitVec.ofNat_add,BitVec.ofNat_mul]
  rfl

theorem Input.trailerFields (a : Input m p) (valid : a.x.space ≤ 2) (ne : a.x.occupied ≠ []) :
    Field p (trailerPtr p a.ring) a.ring.trailer ∧
    Field p (trailerPtr p a.ring+16) (a.ring.trailer+16) := by
  obtain ⟨al,hi⟩ := ((a.data valid).nonempty ne).trailer.fits
  refine ⟨⟨rfl,by omega,al⟩,⟨?_,by omega,by omega⟩⟩
  rw [trailerPtr,BitVec.ofNat_add,BitVec.add_assoc];rfl

private theorem clearRead (a : Input m p) {i v : Nat} (far : a.c+1400 ≤ i)
    (word : (readWord (stateBytes m p) i).toNat = v) :
    readWord (cleared (stateBytes m p) a.c a.x) i = BitVec.ofNat 64 v := by
  have limits := timer_bounds a.c a.x
  rw [cleared_away _ _ _ _ (by omega),← word,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem Input.ringCap (a : Input m p) (valid : a.x.space ≤ 2) (ne : a.x.occupied ≠ []) :
    readWord (cleared (stateBytes m p) a.c a.x) (a.c+2200) = BitVec.ofNat 64 a.ring.capacity := by
  have ring := (a.data valid).nonempty ne
  refine clearRead a ?_ ring.capacity
  have after := ring.afterTable
  omega

theorem Input.ringBase (a : Input m p) (valid : a.x.space ≤ 2) (ne : a.x.occupied ≠ []) :
    readWord (cleared (stateBytes m p) a.c a.x) (a.c+2192) = BitVec.ofNat 64 a.ring.base := by
  have ring := (a.data valid).nonempty ne
  refine clearRead a ?_ ring.base
  have after := ring.afterTable
  omega

theorem Input.historyBase (a : Input m p) (valid : a.x.space ≤ 2) (ne : a.x.occupied ≠ []) :
    readWord (cleared (stateBytes m p) a.c a.x) (a.ring.trailer) = BitVec.ofNat 64 a.ring.historyBase := by
  have ring := (a.data valid).nonempty ne
  refine clearRead a ?_ ring.trailer.base
  have after := ring.afterTable
  unfold Ring.trailer; omega

theorem Input.historyLength (a : Input m p) (valid : a.x.space ≤ 2) (ne : a.x.occupied ≠ []) :
    readWord (cleared (stateBytes m p) a.c a.x) (a.ring.trailer+16) = BitVec.ofNat 64 a.x.history.length := by
  have ring := (a.data valid).nonempty ne
  refine clearRead a ?_ ring.trailer.count
  have after := ring.afterTable
  unfold Ring.trailer; omega

end Quic.DetectLoss.Registered
