import Proofs.QuicAckFrameStage

namespace Quic.AckFrame.Registered
open Quic.Baseline Quic.HeapAlloc EthLib.Networking.Quic
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (offset_in offset_nat)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt submem)
open Quic.StreamDropRx (readLE_agree read_write_eq)

def ContainsWire (p : Profile) (b : Buffers) (m : Bytes) (v : Varint) :=
  ∀ i (hi : i < (Varint.encodeList v).length),
    m ((b.wire p).toNat + i) = (Varint.encodeList v)[i]

structure Served (p : Profile) (b : Buffers) (m t : Bytes) (v : Varint) : Prop where
  kept : ∀ a : Address, ¬ (Region.mk (b.out p) 16).Contains a → t a.toNat = m a.toNat
  size : wordAt t (b.out p) = BitVec.ofNat 64 (Varint.encodeList v).length
  wire : ContainsWire p b t v

variable {p : Profile} {b : Buffers} {v : Varint} {m t : Bytes}

theorem widthNumber (v : Varint) :
    Vput.widthClass (number v) = (Varint.encodeList v).length := by
  rw [Vput.widthClass,numberNat,encoding_size]

theorem Geometry.wireByte (g : Geometry p b) {i : Nat} (hi : i < 8) :
    (Vput.wireAddress (b.out p) i).toNat = (b.wire p).toNat + i := by
  have eq := offset_nat g.outValid (d := 8+i) (w := 1) (by change 8+i+1 ≤ 16;omega) (by decide)
  change (Vput.wireAddress (b.out p) i).toNat = (b.out p).toNat + (8+i) at eq
  rw [eq,g.outNat,g.wireNat]
  omega

theorem Geometry.outAddress (g : Geometry p b) (a : Address)
    (outside : ¬ (Region.mk (b.out p) 16).Contains a) {n : Nat} (small : n ≤ 8) :
    ∀ i < 8+n, a ≠ b.out p + BitVec.ofNat 64 i := by
  intro i hi eq
  apply outside
  rw [eq]
  exact offset_in g.outValid (a := b.out p) (w := 16)
    (by simp [HeapAlloc.Registered.inside]) (by omega)

theorem Served.packet (h : Served p b m t v) (g : Geometry p b) : SamePacket b m t := by
  intro j hj
  have eq : (b.state + BitVec.ofNat 64 j).toNat = b.state.toNat + j :=
    offset_nat g.state (d := j) (w := 1) hj (by decide)
  rw [← eq]
  apply h.kept
  intro hit
  apply g.stateApart (r := b.stack p) (by simp) _ _ (submem (Geometry.inStack g.outArea) hit)
  simp only [Region.Contains,Buffers.arena,eq]
  omega

theorem Served.word (h : Served p b m t v) {a : Address} (fit : a.toNat+8 ≤ 2^64)
    (apart : a.toNat+8 ≤ (b.out p).toNat ∨ (b.out p).toNat+16 ≤ a.toNat) :
    wordAt t a = wordAt m a := by
  apply congrArg (BitVec.ofNat 64)
  apply readLE_agree
  intro i hi
  have eq : (a + BitVec.ofNat 64 i).toNat = a.toNat+i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
      Nat.mod_eq_of_lt (by omega)]
  rw [← eq]
  apply h.kept
  simp only [Region.Contains,eq]
  omega

theorem Served.cursor (h : Served p b m t v) (g : Geometry p b) :
    wordAt t (b.cursor p) = wordAt m (b.cursor p) := by
  apply h.word g.cursorCell.fit
  rw [g.cursorNat,g.outNat]
  omega

end Quic.AckFrame.Registered
