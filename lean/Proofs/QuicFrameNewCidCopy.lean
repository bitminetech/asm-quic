import Proofs.QuicFrameNewCidPadding
import Proofs.QuicStreamDropRxWords

namespace Quic.FrameNewCid.Registered
open Quic.Baseline Quic.HeapAlloc
open Quic.StreamFree.Registered (written wordAt submem)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_in)
open Quic.Put24.Contract (Profile)
open Quic.Vget (relativeAddress)

variable {b : Buffers} {m n orig : Bytes} {p : Profile} {v : Address}

def PacketSame (b : Buffers) (m orig : Bytes) :=
  ∀ u : Address, b.source.Contains u → m u.toNat = orig u.toNat

theorem PacketSame.refl (b : Buffers) (m : Bytes) : PacketSame b m m :=
  fun _ _ => rfl

theorem PacketSame.word (h : PacketSame b m orig) (g : Geometry p b)
    (d w : Nat) (ok : d+8 ≤ 2520) : PacketSame b (saveWord b m d w) orig := by
  intro u hu
  rw [← h u hu]
  simp only [saveWord,written,Write.apply]
  rw [if_neg]
  intro hit
  have loc := Quic.HeapAlloc.Registered.inside_offset (d := d) (w := 8)
    (Quic.StreamFree.Registered.subvalid g.arena g.slot_inside) ok (by decide)
  exact g.stateSep _ (by simp) u (submem g.slot_inside (submem loc hit)) hu

theorem PacketSame.byte (h : PacketSame b m orig) (g : Geometry p b)
    (hit : b.arena.Contains v) (w : UInt8) : PacketSame b (edit m v w) orig := by
  intro u hu
  have ne : u.toNat ≠ v.toNat := fun eq =>
    g.stateSep _ (by simp) v hit (BitVec.eq_of_toNat_eq eq ▸ hu)
  exact (if_neg ne).trans (h u hu)

def slotByte (b : Buffers) (d : Nat) := slotBase b + BitVec.ofNat 64 d

theorem slot_hit (g : Geometry p b) {d : Nat} (hd : d < 2520) :
    b.arena.Contains (slotByte b d) :=
  offset_in g.arena g.slot_inside hd

def copied (b : Buffers) (orig m : Bytes) (src dst : Nat) : Nat → Bytes
  | 0 => m
  | i+1 => edit (copied b orig m src dst i) (slotByte b (dst+i))
      (orig (relativeAddress b.packet (src+i)).toNat)

theorem PacketSame.copy (h : PacketSame b m orig) (g : Geometry p b)
    (src dst n : Nat) (ok : dst+n ≤ 2520) :
    PacketSame b (copied b orig m src dst n) orig := by
  induction n with
  | zero => exact h
  | succ n ih => exact (ih (by omega)).byte g (slot_hit g (by omega)) _

theorem PacketSame.pad (h : PacketSame b m orig) (g : Geometry p b)
    (off : Nat) (x : Prefix) (ok : off+56 ≤ 2520) : PacketSame b (padded b m off x) orig := by
  unfold padded
  repeat' first | apply PacketSame.word _ g _ _ (by omega) | exact h

theorem PacketSame.active (h : PacketSame b m orig) (g : Geometry p b) :
    PacketSame b (marked b m) orig :=
  h.word g _ _ (by decide)

theorem PacketSame.promoted (h : PacketSame b m orig) (g : Geometry p b) :
    PacketSame b (promote b m) orig := by
  simp only [promote,List.foldl_cons,List.foldl_nil,moveWord]
  repeat' first | apply PacketSame.word _ g _ _ (by decide) | exact h

def installed (b : Buffers) (orig m : Bytes) (h : Prefix) (off : Nat) :=
  let start := padded b m off h
  let ids := copied b orig start (h.cursor+1) (off+8) h.size
  copied b orig ids (h.cursor+1+h.size) (off+40) 16

def ByteWrite (mem out : Bytes) (v : Address) (value : UInt8) :=
  ∀ a : Address, out a.toNat = if a = v then value else mem a.toNat

theorem ByteWrite.view {x : UInt8} (w : ByteWrite m n v x) (h : View b m orig) :
    View b n (edit orig v x) := by
  intro a ha
  simp only [w a,edit,BitVec.toNat_inj,h a ha]

theorem ByteWrite.spill {x : UInt8} (w : ByteWrite m n v x) (g : Geometry p b)
    (hit : b.arena.Contains v) {u : Address} (slot : inside (b.stack p) u 8) :
    wordAt n u = wordAt m u := by
  unfold wordAt
  apply congrArg (BitVec.ofNat 64)
  apply Quic.StreamDropRx.readLE_agree
  intro i hi
  have bound := Quic.StreamFree.Registered.subvalid g.stack slot
  have size : u.toNat+8 ≤ 2^64 := bound
  let a := BitVec.ofNat 64 (u.toNat+i)
  have pos : a.toNat = u.toNat+i := nat64 (by omega)
  have inStack : (b.stack p).Contains a := submem slot (by
    change u.toNat ≤ a.toNat ∧ a.toNat < u.toNat+8
    omega)
  have ne : a ≠ v := fun eq => g.stateSep _ (by simp) a (eq.symm ▸ hit) inStack
  rw [← pos,w,if_neg ne]

end Quic.FrameNewCid.Registered
