import Proofs.QuicTPWriteServed
namespace Quic.TPWrite.Registered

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

def dest (b : Buffers) (off : Nat) := (b.answer + 8) + BitVec.ofNat 64 off
variable {p : Profile} {b : Buffers} {v : Varint} {s t m : Bytes} {i off : Nat} {u : UInt8}

theorem Geometry.packetByte (g : Geometry p b) (h : off < 88) : b.arena.Contains (dest b off) :=
  offset_in g.state (a := (b.answer + 8)) (w := 88) (by simp [HeapAlloc.Registered.inside,Buffers.arena]) h

theorem Geometry.destNat (g : Geometry p b) (h : off < 88) :
    (dest b off).toNat = (b.answer + 8).toNat + off :=
  offset_nat g.state (d := off) (w := 1) h (by decide)

theorem dest_add (b : Buffers) (off i : Nat) :
    dest b off + BitVec.ofNat 64 i = dest b (off + i) := by
  rw [dest,BitVec.add_assoc,← BitVec.ofNat_add];rfl

theorem ByteWrite.packet (h : ByteWrite m t (dest b off) u) (g : Geometry p b)
    (ok : off < 88) : packet b m t off [u] := by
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
    (ok : off < 88) : StackSame p b m t := by
  intro a hit
  rw [h,if_neg]
  intro eq
  subst a
  exact g.stateApart (by simp) _ (g.packetByte ok) hit

theorem StackSame.trans (h : StackSame p b m s) (d : StackSame p b s t) :
    StackSame p b m t := fun x hit => (d x hit).trans (h x hit)


def source (base : Address) (j : Nat) := base + BitVec.ofNat 64 j

theorem source_add (base : Address) (i : Nat) :
    source base i + 1 = source base (i+1) := by
  rw [source,source,BitVec.ofNat_add,BitVec.add_assoc];rfl

theorem Stable.compose (h : Stable p b s m) (d : Stable p b t s) :
    Stable p b t m := fun a hit => (d a hit).trans (h a hit)

theorem ByteWrite.stable (h : ByteWrite m t (dest b off) u) (g : Geometry p b)
    (ok : off < 88) : Stable p b t m := by
  intro a ha
  rw [h,if_neg]
  intro eq
  exact ha.2.1 (eq.symm ▸ g.packetByte ok)

structure FromBytes (p : Profile) (b : Buffers) (m : Bytes) (r : Address) (xs : List UInt8) : Prop where
  scope : ∀ j < xs.length, inside b.record (source r j) 1 ∨ inside (b.stack p) (source r j) 1
  data : ∀ j (hj : j < xs.length), m (source r j).toNat = xs[j]

variable {r : Address} {xs : List UInt8} {key : Varint}

theorem FromBytes.encoded (g : Geometry p b) (h : Served p b m t key v) :
    FromBytes p b t (field p b 40) (TPInt.encode key v) := by
  have room : (TPInt.encode key v).length ≤ 17 := by
    let i : TPInt.Registered.Inputs :=
      ⟨BitVec.ofNat 64 key.val,BitVec.ofNat 64 v.val,17,
        by have := key.isLt; simp only [BitVec.toNat_ofNat]; omega,
        by have := v.isLt; simp only [BitVec.toNat_ofNat]; omega⟩
    have same := TPInt.Registered.wireEncode i
    have id : (⟨i.id.toNat,i.idValid⟩ : Varint) = key := Fin.ext (by
      have := key.isLt; simp only [i,BitVec.toNat_ofNat];omega)
    have val : (⟨i.value.toNat,i.valueValid⟩ : Varint) = v := Fin.ext (by
      have := v.isLt; simp only [i,BitVec.toNat_ofNat];omega)
    rw [id,val] at same
    rw [same]
    exact (TPInt.Registered.wireSpec i).1.2
  constructor
  · intro j hj
    right
    apply Quic.StreamFree.Registered.subinside (Geometry.inStack
      (g.workFit (i := 40) (n := 24) (by decide) (by decide) (by decide)).1)
    exact inside_offset (g.workValid (i := 40) (n := 24) (by decide) (by decide) (by decide))
      (d := j) (w := 1) (by change j+1 ≤ 24;omega) (by decide)
  · intro j hj
    rw [source,offset_nat (g.workValid (i := 40) (n := 24) (by decide) (by decide) (by decide))
      (d := j) (w := 1) (by change j+1 ≤ 24;omega) (by decide)]
    exact h.wire j hj

theorem FromBytes.borrow (g : Geometry p b) (f : Stable p b t m)
    {d : Nat} (fit : d+xs.length ≤ 264)
    (data : ∀ j (hj : j < xs.length), m (b.connection.toNat+d+j) = xs[j]) :
    FromBytes p b t (b.connection+BitVec.ofNat 64 d) xs := by
  have eq (j : Nat) : source (b.connection + BitVec.ofNat 64 d) j =
      b.record.base + BitVec.ofNat 64 (d+j) := by rw [source,BitVec.add_assoc,← BitVec.ofNat_add]; rfl
  have insideAt (j : Nat) (hj : j < xs.length) : d+j+1 ≤ b.record.size := by
    change d+j+1 ≤ 264; omega
  constructor
  · intro j hj
    rw [eq]
    exact .inl (inside_offset g.record (insideAt j hj) (by decide))
  · intro j hj
    rw [eq,f _ (g.borrowedSafe (by simp) (offset_in g.record
      (w := b.record.size) ⟨Nat.le_refl _,Nat.le_refl _⟩ (show d+j < b.record.size from insideAt j hj))),
      offset_nat g.record (insideAt j hj) (by decide),← Nat.add_assoc]
    exact data j hj

structure Copying (p : Profile) (b : Buffers) (m t : Bytes) (off : Nat) (r : Address) (xs : List UInt8) (i : Nat) : Prop where
  wire : FromBytes p b m r xs
  fit : off + xs.length ≤ 88
  index : i ≤ xs.length
  stable : Stable p b t m
  stack : StackSame p b m t
  bytes : packet b m t off (xs.take i)

theorem Copying.start (wire : FromBytes p b m r xs) (fit : off + xs.length ≤ 88) :
    Copying p b m m off r xs 0 :=
  ⟨wire,fit,Nat.zero_le _,fun _ _ => rfl,fun _ _ => rfl,packet.empty (by omega) (fun _ _ => rfl)⟩

theorem Copying.read (h : Copying p b m s off r xs i) (g : Geometry p b)
    (hi : i < xs.length) :
    s (source r i).toNat = xs[i] := by
  rw [← h.wire.data i hi]
  rcases h.wire.scope i hi with recIn|stackIn
  · exact h.stable _ (g.borrowedSafe (r := b.record) (by simp) ⟨recIn.1,recIn.2⟩)
  · exact h.stack _ ⟨stackIn.1,stackIn.2⟩

theorem Copying.step (h : Copying p b m s off r xs i) (g : Geometry p b)
    (hi : i < xs.length)
    (store : ByteWrite s t (dest b (off+i)) (s (source r i).toNat)) :
    Copying p b m t off r xs (i+1) := by
  have ok : off+i < 88 := by have := h.fit; omega
  rw [h.read g hi] at store
  have outside := store.stable g ok
  refine ⟨h.wire,h.fit,hi,h.stable.compose outside,h.stack.trans (store.stack g ok),?_⟩
  rw [List.take_succ_eq_append_getElem hi]
  apply h.bytes.append
  rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt hi)]
  exact store.packet g ok

theorem Copying.done (h : Copying p b m t off r xs xs.length) :
    packet b m t off xs := by
  simpa only [List.take_length] using h.bytes

end Quic.TPWrite.Registered
