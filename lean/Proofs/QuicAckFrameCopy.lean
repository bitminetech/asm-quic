import Proofs.QuicAckFrameDeposit
namespace Quic.AckFrame.Registered

open Quic.Baseline Quic.HeapAlloc EthLib.Networking.Quic
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (submem wordAt)
open Quic.StreamDropRx (readLE_agree)

def ByteWrite (m t : Bytes) (v : Address) (u : UInt8) :=
  ∀ a : Address, t a.toNat = if a = v then u else m a.toNat

def StackSame (p : Profile) (b : Buffers) (m t : Bytes) :=
  ∀ a, (b.stack p).Contains a → t a.toNat = m a.toNat

def dest (b : Buffers) (off : Nat) := b.state + BitVec.ofNat 64 off
def source (p : Profile) (b : Buffers) (i : Nat) := b.wire p + BitVec.ofNat 64 i

variable {p : Profile} {b : Buffers} {v : Varint} {s t m : Bytes} {i off : Nat} {u : UInt8}

theorem Geometry.packetByte (g : Geometry p b) (h : off < 1184) : b.arena.Contains (dest b off) :=
  offset_in g.state (a := b.state) (w := 1184) (by simp [HeapAlloc.Registered.inside,Buffers.arena]) h

theorem Geometry.sourceByte (g : Geometry p b) (h : i < 8) : (b.stack p).Contains (source p b i) :=
  offset_in g.stack g.wireCell.read h

theorem Geometry.destNat (g : Geometry p b) (h : off < 1184) :
    (dest b off).toNat = b.state.toNat + off :=
  offset_nat g.state (d := off) (w := 1) h (by decide)

theorem Geometry.sourceNat (g : Geometry p b) (h : i < 8) :
    (source p b i).toNat = (b.wire p).toNat + i :=
  offset_nat (r := ⟨b.wire p,8⟩) g.wireCell.fit (d := i) (w := 1) h (by decide)

theorem dest_add (b : Buffers) (off i : Nat) :
    dest b off + BitVec.ofNat 64 i = dest b (off + i) := by
  rw [dest,BitVec.add_assoc,← BitVec.ofNat_add];rfl

theorem source_add (p : Profile) (b : Buffers) (i : Nat) :
    source p b i + 1 = source p b (i+1) := by
  rw [source,source,BitVec.ofNat_add,BitVec.add_assoc];rfl

theorem ByteWrite.packet (h : ByteWrite m t (dest b off) u) (g : Geometry p b)
    (ok : off < 1184) : packet b m t off [u] := by
  apply packet.ofChange ok
  · intro j hj
    have : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
    subst j
    rw [Nat.add_zero,← g.destNat ok,h,if_pos rfl]
    rfl
  · intro j hj hj'
    change j < off ∨ off+1 ≤ j at hj'
    have diff : dest b j ≠ dest b off := by
      intro eq
      have val := congrArg BitVec.toNat eq
      rw [g.destNat hj,g.destNat ok] at val
      omega
    rw [← g.destNat hj,h,if_neg diff]

theorem ByteWrite.stack (h : ByteWrite m t (dest b off) u) (g : Geometry p b)
    (ok : off < 1184) : StackSame p b m t := by
  intro a hit
  rw [h,if_neg]
  intro eq
  subst a
  exact g.stateApart (by simp) _ (g.packetByte ok) hit

theorem StackSame.trans (h : StackSame p b m s) (d : StackSame p b s t) :
    StackSame p b m t := fun x hit => (d x hit).trans (h x hit)

theorem StackSame.keeps (h : StackSame p b m t) (g : Geometry p b) : Keeps p b m t := by
  intro x hx
  have sub : inside (b.scratch p) x 8 := by
    have := hx.1
    have := g.stack_nat
    have := g.fp_nat
    have := g.below
    simp only [inside,Buffers.scratch,Buffers.locals,writable] at *
    omega
  apply congrArg (BitVec.ofNat 64)
  apply readLE_agree
  intro j hj
  have fit : x.toNat + 8 ≤ 2^64 := Quic.StreamFree.Registered.subvalid g.scratch sub
  have pos : (x + BitVec.ofNat 64 j).toNat = x.toNat + j :=
    offset_nat (r := ⟨x,8⟩) fit (d := j) (w := 1) hj (by decide)
  rw [← pos]
  exact h _ (offset_in g.stack (Geometry.inStack sub) hj)

structure Copying (p : Profile) (b : Buffers) (m t : Bytes) (off : Nat) (v : Varint) (i : Nat) : Prop where
  wire : ContainsWire p b m v
  fit : off + (Varint.encodeList v).length ≤ 1184
  index : i ≤ (Varint.encodeList v).length
  stable : Stable p b t m
  stack : StackSame p b m t
  bytes : packet b m t off ((Varint.encodeList v).take i)

theorem Copying.start (wire : ContainsWire p b m v) (fit : off + (Varint.encodeList v).length ≤ 1184) :
    Copying p b m m off v 0 :=
  ⟨wire,fit,Nat.zero_le _,fun _ _ => rfl,fun _ _ => rfl,packet.empty (by omega) (fun _ _ => rfl)⟩

theorem Copying.read (h : Copying p b m s off v i) (g : Geometry p b)
    (hi : i < (Varint.encodeList v).length) :
    s (source p b i).toNat = (Varint.encodeList v)[i] := by
  have lt := Nat.lt_of_lt_of_le hi (length_le v)
  rw [h.stack _ (g.sourceByte lt),g.sourceNat lt,h.wire i hi]

theorem Copying.step (h : Copying p b m s off v i) (g : Geometry p b)
    (hi : i < (Varint.encodeList v).length)
    (store : ByteWrite s t (dest b (off+i)) (s (source p b i).toNat)) :
    Copying p b m t off v (i+1) := by
  have ok : off+i < 1184 := by have := h.fit; omega
  rw [h.read g hi] at store
  have outside : Stable p b t s := by
    intro a ha
    rw [store,if_neg]
    intro eq
    exact ha.2.1 (eq.symm ▸ g.packetByte ok)
  refine ⟨h.wire,h.fit,hi,h.stable.compose outside,h.stack.trans (store.stack g ok),?_⟩
  rw [List.take_succ_eq_append_getElem hi]
  apply h.bytes.append
  rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt hi)]
  exact store.packet g ok

theorem Copying.done (h : Copying p b m t off v (Varint.encodeList v).length) :
    packet b m t off (Varint.encodeList v) := by
  simpa only [List.take_length] using h.bytes

theorem widthPos (v : Varint) : 0 < (Varint.encodeList v).length := by
  rw [encoding_size]
  repeat first | decide | split

end Quic.AckFrame.Registered
