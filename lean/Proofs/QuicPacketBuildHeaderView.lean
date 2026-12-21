import Proofs.QuicPacketBuildFrameReply

namespace Quic.PacketBuild.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.StreamFree.Registered (wordAt wordWritten wordPreserved written submem subvalid)
open Quic.StreamRead (address)
open Quic.AppFrames.Registered (Slot SlotWords Views)

variable {p : Profile} {b : Buffers} {m t : Bytes} {prior now : Word}
    {slots : List (Nat × Address)} {xs : List UInt8} {gap n : Nat}
    {r : Address} {targets : FrameTargets} {header payload : Nat → Prop}

open Quic.AppFrames.Registered (byteView)
open Quic.StreamOut.Registered (regionByte)
open Quic.StreamRead (snapshot)
variable {u orig : Bytes} {head : Header} {res : Result}

def extent (head : Header) :=
  head.leading.length + head.gap + head.trailing.length

structure HeaderView (b : Buffers) (orig t : Bytes) (head : Header) : Prop where
  fit : b.start + extent head ≤ 1184
  prefixBytes : snapshot (byteView t) b.cursor head.leading.length = head.leading
  lengthGap : ∀ i < head.gap, let v := b.atByte (head.leading.length+i)
    t v.toNat = orig v.toNat
  numberBytes : snapshot (byteView t) (b.atByte (head.leading.length + head.gap))
    head.trailing.length = head.trailing
  leading : ∀ i < b.start, t (address b.output i).toNat = orig (address b.output i).toNat

theorem snapshotEq {v : Address} (eq : ∀ i < n, t (address v i).toNat = m (address v i).toNat) :
    snapshot (byteView t) v n = snapshot (byteView m) v n := by
  unfold snapshot
  apply List.map_congr_left
  exact fun i hi => eq i (List.mem_range.mp hi)

theorem HeaderView.transfer (h : HeaderView b orig m head)
    (eq : ∀ i < b.start+extent head, t (address b.output i).toNat = m (address b.output i).toNat) :
    HeaderView b orig t head := by
  have atPos (i : Nat) (hi : i < extent head) : t (b.atByte i).toNat = m (b.atByte i).toNat := by
    rw [byteAddr]
    exact eq _ (by omega)
  refine ⟨h.fit,?_,?_,?_,fun i hi => (eq i (by omega)).trans (h.leading i hi)⟩
  · exact (snapshotEq (fun i hi => atPos i (by unfold extent;omega))).trans h.prefixBytes
  · intro i hi
    exact (atPos _ (by unfold extent;omega)).trans (h.lengthGap i hi)
  · refine (snapshotEq ?_).trans h.numberBytes
    intro i hi
    rw [atByte_add]
    exact atPos _ (by unfold extent;omega)

theorem numberedAway (g : Geometry p b) (m : Bytes) {v : Address} (hit : b.wire.Contains v) :
    numbered b m v.toNat = m v.toNat := by
  have out : ¬ b.record.Contains v := fun hr => g.recordWire v hr hit
  erw [numbered,outsideStore (g.packetWord (i := 24) (by decide)) out,identifiedOutside g m out]

theorem lengthAway (g : Geometry p b) (m : Bytes) (n gap : Nat) {v : Address} (hit : b.wire.Contains v) :
    withLength b m n gap v.toNat = m v.toNat := by
  unfold withLength
  split
  · exact numberedAway g m hit
  · have out : ¬ b.record.Contains v := fun hr => g.recordWire v hr hit
    erw [outsideStore (g.packetWord (i := 56) (by decide)) out,numberedAway g m hit]

theorem Geometry.before (g : Geometry p b) {i : Nat} (hi : i < b.start) :
    b.wire.Contains (address b.output i) ∧ (address b.output i).toNat < b.cursor.toNat := by
  have bound := g.start
  have lt : i < 1184 := by omega
  have pos : (address b.output i).toNat = b.output.toNat+i :=
    offset_nat g.wire (d := i) (w := 1) lt (by decide)
  exact ⟨regionByte g.wire lt,by rw [pos,g.cursor_nat (by omega)];omega⟩

theorem HeaderWritten.view (h : HeaderWritten p b m t slots xs gap) (g : Geometry p b) :
    HeaderView b m t (completeHeader b xs gap) := by
  obtain ⟨a,c,first,last,bank⟩ := h.data
  have fit : b.start+(xs.length+gap+4) ≤ 1184 := h.fit
  have wire (v : Address) (hv : b.wire.Contains v) : t v.toNat = c v.toNat := by
    have out : ¬ b.record.Contains v := fun hr => g.recordWire v hr hv
    erw [bank.wire g hv,outsideStore (g.packetWord (i := 8) (by decide)) out]
  have initial (i : Nat) (hi : i < xs.length+gap) :
      t (b.atByte i).toNat = a (b.atByte i).toNat := by
    rw [wire _ (g.atByteHit (by omega))]
    apply last.kept
    left
    rw [g.atByteNat (by omega),g.atByteNat (by omega)]
    omega
  refine ⟨h.fit,?_,?_,?_,?_⟩
  · have eq : snapshot (byteView t) b.cursor xs.length = snapshot (byteView a) b.cursor xs.length :=
      snapshotEq (fun i hi => initial i (by omega))
    exact eq.trans first.view
  · intro i hi
    change i < gap at hi
    change t (b.atByte (xs.length+i)).toNat = m (b.atByte (xs.length+i)).toNat
    rw [initial _ (by omega),first.kept _ (Or.inr (by
      rw [g.atByteNat (by omega),g.cursor_nat (by omega)];omega))]
    exact lengthAway g _ _ _ (g.atByteHit (by omega))
  · change snapshot (byteView t) (b.atByte (xs.length+gap)) (pnBytes b).length = pnBytes b
    refine (snapshotEq ?_).trans last.view
    intro i hi
    change i < 4 at hi
    rw [atByte_add]
    exact wire _ (g.atByteHit (by omega))
  · intro i hi
    obtain ⟨hit,before⟩ := g.before hi
    rw [wire _ hit,last.kept _ (Or.inl (by
      rw [g.atByteNat (by omega)];rw [g.cursor_nat (by omega)] at before;omega)),
      first.kept _ (.inl before)]
    exact lengthAway g _ _ _ hit

theorem Prefix.blockedView (h : Prefix p b m t slots xs) (g : Geometry p b) :
    HeaderView b m t ⟨xs,0,[],false⟩ := by
  obtain ⟨a,put,bank⟩ := h.written
  have fit := h.fit
  refine ⟨fit,?_,by intro i hi;exact False.elim (Nat.not_lt_zero _ hi),rfl,?_⟩
  · have eq : snapshot (byteView t) b.cursor xs.length = snapshot (byteView a) b.cursor xs.length :=
      snapshotEq (fun i hi => bank.wire g (g.atByteHit (n := i) (by omega)))
    exact eq.trans put.view
  · intro i hi
    obtain ⟨hit,before⟩ := g.before hi
    rw [bank.wire g hit,put.kept _ (.inl before)]
    exact numberedAway g _ hit

end Quic.PacketBuild.Registered
