import Proofs.QuicStreamAckedLossFacts

namespace Quic.StreamAcked.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.HeapFree.Registered (inside)
open Quic.StreamLost.Linked (sites childPC text entry)
open Quic.StreamLoss.Registered (frameSize stackLimit Holds)
open Quic.RangesAdd (Interval)

variable {pr : Profile} {l : Load pr} {d : Children l} {p : Buffers}
variable {v : Address} {s : Nat} {m orig : Bytes} {r : Interval}

private theorem rewind (base : Address) (a b c : Nat) (h : c ≤ a) :
    base + BitVec.ofNat 64 (a+b) - BitVec.ofNat 64 b - BitVec.ofNat 64 c =
    base + BitVec.ofNat 64 (a-c) := by
  rw [BitVec.ofNat_add,show BitVec.ofNat 64 a = BitVec.ofNat 64 (a-c) + BitVec.ofNat 64 c by
    rw [← BitVec.ofNat_add,Nat.sub_add_cancel h]]
  bv_omega

theorem Bound.loss_window (h : Bound d p) (s : Nat)
    (im : ∀ i (hi : i < (image pr).length), m (p.entry.toNat+i) = (image pr)[i]) :
    let r := (lossLayout p pr s).entryText pr (lossSite pr)
    r.Valid ∧ (∀ a, r.Contains a → (p.code pr).Contains a) ∧ Holds m r (lossSite pr).window := by
  let bs := (lossSite pr).window
  let off := lossOff pr
  obtain ⟨pre,pos,fit,exactBytes⟩ := (lossFacts pr).2.2.2
  let r := (lossLayout p pr s).entryText pr (lossSite pr)
  have pc : r.base = p.entry + BitVec.ofNat 64 off := by
    exact rewind p.entry _ pr.callLength _ pre
  have loc : r.base.toNat = p.entry.toNat + off := by
    rw [pc]
    exact offset_nat h.valid fit pos
  have valid : p.entry.toNat + (image pr).length ≤ 2^64 := h.valid
  have end_ : off + bs.length ≤ (image pr).length := fit
  refine ⟨?_,?_,rfl,?_⟩
  · change r.base.toNat + bs.length ≤ 2^64
    omega
  · intro a hit
    change r.base.toNat ≤ a.toNat ∧ a.toNat < r.base.toNat + bs.length at hit
    change p.entry.toNat ≤ a.toNat ∧ a.toNat < p.entry.toNat + (image pr).length
    omega
  · intro i hi
    change i < bs.length at hi
    change m (r.base.toNat+i) = bs[i]
    have lt : off + i < (image pr).length := by omega
    have atByte := congrArg (fun x : List UInt8 => x[i]?) exactBytes
    change (((image pr).drop off).take bs.length)[i]? = bs[i]? at atByte
    rw [List.getElem?_take,if_pos hi,List.getElem?_drop] at atByte
    rw [List.getElem?_eq_getElem lt,List.getElem?_eq_getElem hi] at atByte
    rw [loc,Nat.add_assoc,im _ lt,Option.some.inj atByte]

end Quic.StreamAcked.Registered
