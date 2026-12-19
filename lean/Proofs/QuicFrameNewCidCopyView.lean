import Proofs.QuicFrameNewCidLists

namespace Quic.FrameNewCid.Registered

open Quic.HeapAlloc (Bytes readLE Write)
open Quic.StreamDropRx (readLE_bound readLE_succ readLE_agree)
open Quic.Put24.Contract (Profile)
open EthLib.Base.ByteOrder (toLE)

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
variable {b : Buffers} {p : Profile} {m orig : Bytes}


open Quic.Vget (relativeAddress)
open Quic.HeapAlloc.Registered (offset_nat)

theorem segment_append (m : Bytes) (d i j : Nat) :
    segment m d (i+j) = segment m d i ++ segment m (d+i) j := by
  apply List.ext_getElem
  · simp
  intro k hk _
  by_cases h : k < i
  · rw [List.getElem_append_left (by simpa)]
    simp only [segment,List.getElem_ofFn]
  · rw [List.getElem_append_right (by rw [segment_length]; omega)]
    simp only [segment,List.getElem_ofFn,List.length_ofFn]
    rw [show d+i+(k-i) = d+k by omega]

theorem single_edit (g : Geometry p b) (d : Nat) (hd : d < 2520) (x : UInt8) :
    view (edit m (slotByte b d) x) b.state = place (view m b.state) (b.conn+d) [x] := by
  have pos : (slotByte b d).toNat = b.state.toNat + (b.conn+d) := by
    unfold slotByte
    rw [offset_nat (w := 1) (d := d) (StreamFree.Registered.subvalid g.arena g.slot_inside)
      (show d+1 ≤ 2520 by omega) (by decide)]
    rw [g.slot_pos,Nat.add_assoc]
  funext i
  by_cases h : i = b.conn+d
  · subst i
    simp [view,edit,pos,place]
  rw [place_out _ _ _ _ (by simp;omega)]
  simp only [view,edit,pos,if_neg (show b.state.toNat+i ≠ b.state.toNat+(b.conn+d) by omega)]

theorem copied_view (g : Geometry p b) (src dst n : Nat)
    (hi : src+n ≤ b.stop) (hd : dst+n ≤ 2520) :
    view (copied b orig m src dst n) b.state =
      place (view m b.state) (b.conn+dst) (segment (view orig b.packet) src n) := by
  induction n with
  | zero => funext i; rw [copied,place_out _ _ _ _ (by rw [segment_length]; omega)]
  | succ n ih =>
    have pt : (relativeAddress b.packet (src+n)).toNat = b.packet.toNat+(src+n) :=
      offset_nat (d := src+n) (w := 1) g.source hi (by decide)
    rw [copied,single_edit g _ (by omega),ih (by omega) (by omega),pt,
        segment_append _ _ n 1,place_append,segment_length,Nat.add_assoc b.conn dst n]
    simp [segment,view]

theorem take_slice (g : Geometry p b) (src n : Nat) (hi : src+n ≤ b.stop) :
    (V3.slice (cpuRead m) b.packet src b.stop).take n =
      segment (view m b.packet) src n := by
  have cap : 48 + b.stop < 2^64 := g.packetCap
  have valid : b.packet.toNat + b.stop ≤ 2^64 := g.source
  apply List.ext_getElem
  · rw [List.length_take,segment_length,FrameStream.sliceLength _ _ _ _ (by omega)]
    omega
  intro i _ hi'
  rw [segment_length] at hi'
  simp only [V3.slice,Vget.wireBytes,List.getElem_take,List.getElem_map,List.getElem_range,
    cpuRead,Vget.relativeAddress,BitVec.toNat_add,BitVec.toNat_ofNat,segment,List.getElem_ofFn,
    Nat.mod_eq_of_lt (show src < 2^64 by omega),
    Nat.mod_eq_of_lt (show b.packet.toNat+src < 2^64 by omega),
    Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show b.packet.toNat+(src+i) < 2^64 by omega),
    UInt8.ofBitVec_toBitVec,view,Nat.add_assoc]

def header (b : Buffers) (orig : Bytes) (h : Prefix) :=
  payload (cpuRead orig) b.packet h.cursor h.size b.stop h.seq h.prior

theorem header_id (g : Geometry p b) (h : Prefix) (ok : Fits h.seq h.prior h.cursor h.size b.stop) :
    (header b orig h).cid = segment (view orig b.packet) (h.cursor+1) h.size := by
  unfold Fits at ok
  exact take_slice g _ _ (by omega)

theorem header_token (g : Geometry p b) (h : Prefix) (ok : Fits h.seq h.prior h.cursor h.size b.stop) :
    (header b orig h).token = segment (view orig b.packet) (h.cursor+1+h.size) 16 := by
  unfold Fits at ok
  have cap : 48 + b.stop < 2^64 := g.packetCap
  unfold header payload
  dsimp only
  rw [V3.tail (cpuRead orig) b.packet (h.cursor+1) b.stop h.size (by omega) (by omega)]
  exact take_slice g _ _ (by omega)

end Quic.FrameNewCid.Registered
