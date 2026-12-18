import Reference.QuicPeerStream
import Proofs.QuicStreamNewResult
import Proofs.QuicStreamDropRxUnlink

namespace Quic.PeerStream

open Quic.HeapAlloc
open Quic.StreamDropRx (read_write_eq write_other)
open EthLib.Networking.Quic (Varint)

variable {l : Layout} {m r : Bytes} {xs : List Nat} {n i k bit : Nat} {id : Varint}

structure Directory (l : Layout) (n : Nat) (m : Bytes) (xs : List Nat) : Prop where
  bounds : StreamFree.Bounds l.base n
  header : StreamFree.Header l.base m
  distinct : xs.Nodup
  chain : StreamFree.Links l.base m l.base.root xs

theorem Input.directory (h : Input l n m xs id) : Directory l n m xs :=
  ⟨h.bounds, h.header, h.distinct, h.chain⟩

theorem Input.limitBound (h : Input l n m xs id) : readLE m (l.base.conn + 2168) 8 ≤ 2^60 := by
  obtain ⟨v, eq, valid⟩ := h.limit
  rw [← eq]
  exact valid

def encode (l : Layout) (bit k : Nat) : Bytes :=
  (Write.mk 8 8 (4 * k + bit)).apply ((Write.mk 0 8 l.base.conn).apply (fun _ => 0))

theorem written (m : Bytes) (a v : Nat) (hv : v < 256^8) :
    readLE ((Write.mk a 8 v).apply m) a 8 = v :=
  (read_write_eq m (Write.mk a 8 v)).trans (Nat.mod_eq_of_lt hv)

theorem decodeWords (buf : Bytes) (o x : Nat) (first : readLE buf 0 8 = o)
    (second : readLE buf 8 8 = x) (last : readLE buf 16 8 = 0) :
    StreamNew.decode buf = ⟨o,x,0⟩ := by
  unfold StreamNew.decode
  rw [first, second, last]

theorem zeroTag : readLE (fun _ => 0) 16 8 = 0 := by decide

theorem decoded (h : StreamFree.Bounds l.base n) (b : bit < 2) (ok : k < 2^60) :
    StreamNew.decode (encode l bit k) = child l bit k := by
  have own : l.owner < 65536 := Nat.lt_trans h.ownerBound h.connBound
  have c : l.base.conn < 256^8 := by
    simp only [StreamFree.Layout.conn, StreamNew.Layout.base, ConnAt.slotOffset, ConnAt.tableOffset,
      ConnAt.stride]
    omega
  have w : 4 * k + bit < 256^8 := by omega
  unfold child encode
  apply decodeWords
  · exact (write_other _ _ _ _ (.inr (by simp))).trans (written _ _ _ c)
  · exact written _ _ _ w
  · exact (write_other _ _ _ _ (.inl (by simp))).trans
      ((write_other _ _ _ _ (.inl (by simp))).trans zeroTag)

theorem Directory.request (d : Directory l n m xs) (eq : StreamNew.decode r = child l bit k) :
    StreamNew.Input l n m r xs :=
  ⟨d.bounds, d.header, by rw [eq]; rfl, d.distinct, d.chain⟩

def countWrite (l : Layout) (k : Nat) : Write := ⟨l.base.conn + 2160, 8, k⟩

theorem add_eq (m : Bytes) (i : Nat) (eq : StreamNew.decode r = child l bit k) :
    add l m bit k i = (countWrite l (k+1)).apply (StreamNew.install l m r i) := by
  unfold add StreamNew.install
  rw [eq]
  rfl

theorem Directory.count (d : Directory l n m xs) (k : Nat) :
    Directory l n ((countWrite l k).apply m) xs := by
  have c : 1480 ≤ l.base.conn := by
    simp only [StreamFree.Layout.conn, ConnAt.slotOffset, ConnAt.tableOffset]
    omega
  have root : l.base.root = l.base.conn + 2184 := rfl
  have before (a w : Nat) (ok : a + w ≤ l.base.conn + 2160) :=
    write_other m (countWrite l k) a w (.inr ok)
  have after (a w : Nat) (ok : l.base.root ≤ a) :=
    write_other m (countWrite l k) a w (.inl (by simp only [countWrite]; omega))
  refine ⟨d.bounds, ?_, d.distinct, d.chain.rebase ?_ ?_⟩
  · exact ⟨(before _ _ (by unfold ConnAt.metadataOffset; omega)).trans d.header.connTable,
      (before _ _ (by omega)).trans d.header.connCount,
      (before _ _ (by unfold StreamAt.metadataOffset; omega)).trans d.header.streamTable,
      (before _ _ (by omega)).trans d.header.streamCount,
      (before _ _ (by omega)).trans d.header.live⟩
  · exact (after _ _ (by omega)).trans d.chain.front_eq
  · intro j _
    have := StreamNew.root_before d.bounds j
    unfold StreamFree.Layout.next
    exact ⟨after _ _ (by omega), after _ _ (by omega), after _ _ (by omega)⟩

theorem Directory.insert (d : Directory l n m xs) (b : bit < 2) (ok : k < 2^60)
    (pick : StreamNew.selected l m = some (i * StreamAt.stride)) :
    Directory l n (add l m bit k i) (i :: xs) := by
  have eq := decoded d.bounds b ok
  have made := StreamNew.created (d.request eq) pick
  rw [add_eq m i eq]
  exact Directory.count ⟨d.bounds, made.header, made.unique, made.links⟩ _

theorem count_after (l : Layout) (m : Bytes) (bit i : Nat) (ok : k < 2^60) :
    readLE (add l m bit k i) (l.base.conn + 2160) 8 = k + 1 := by
  unfold add
  exact (read_write_eq _ (countWrite l (k+1))).trans
    (Nat.mod_eq_of_lt (show k + 1 < 256 ^ 8 by omega))

end Quic.PeerStream
