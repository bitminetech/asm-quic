import Proofs.QuicStreamTellDataList
import Proofs.QuicStreamTellHandleData
import Proofs.QuicStreamTellOpenMemory

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat inside_offset)
open Quic.StreamFree.Registered (subvalid subinside wordAt written)

variable {p : Profile} {b : Buffers} {d n : Nat} {s : State} {q : Request}
    {initial m t : Bytes} {start : Nat} {x : Segment} {slots : List (Nat × Address)}

theorem Geometry.connRead (g : Geometry p b) (fit : d+n ≤ 2520) (pos : 0 < n) :
    inside b.state (b.connection + BitVec.ofNat 64 d) n :=
  subinside g.connInside (inside_offset (subvalid g.state g.connInside) fit pos)

theorem Geometry.connAligned (g : Geometry p b) (fit : d+8 ≤ 2520) (aligned : d%8 = 0) :
    (b.connection + BitVec.ofNat 64 d).toNat % 8 = 0 := by
  have ad : (b.connection + BitVec.ofNat 64 d).toNat = b.connection.toNat+d :=
    offset_nat (subvalid g.state g.connInside) fit (by decide)
  rw [ad,Nat.add_mod,g.connectionAligned,aligned]

theorem Installed.connField (bank : Installed p b m t slots) (g : Geometry p b)
    (fit : d+8 ≤ 2520) :
    wordAt t (b.connection + BitVec.ofNat 64 d) = read64At (localBytes b m) (b.layout.conn+d) := by
  rw [sameWord g.state (g.connRead fit (by decide)) (bank.state g)]
  have ad : (b.connection + BitVec.ofNat 64 d).toNat = b.connection.toNat+d :=
    offset_nat (subvalid g.state g.connInside) fit (by decide)
  simp only [wordAt,ad,g.connection_nat,read64At,HeapAlloc.readLE,localBytes,Nat.add_assoc]

def counters (b : Buffers) (m : Bytes) (u v : Address) (n : Nat) :=
  written (written m (b.stream+312) (u+BitVec.ofNat 64 n))
    (b.connection+2144) (v+BitVec.ofNat 64 n)

theorem PublishedList.counters (lst : PublishedList b initial m start q s) (g : Geometry p b)
    (u v : Address) (n : Nat) :
    PublishedList b initial (Registered.counters b m u v n) start q s :=
  (lst.store (s' := s) g (g.streamRead (d := 312) (by decide) (by decide)) _ rfl rfl).store
    g (g.connRead (d := 2144) (by decide) (by decide)) _ rfl rfl

theorem connAfterCursor (g : Geometry p b) (w : Address) :
    wordAt (written m (b.stream+312) w) (b.connection+2144) = wordAt m (b.connection+2144) := by
  apply sameWord (subvalid g.state g.connInside) (inside_offset (d := 2144)
    (subvalid g.state g.connInside) (by dsimp;decide) (by decide))
  intro z hit
  have ad : (b.stream+312).toNat = b.stream.toNat+312 :=
    offset_nat (subvalid g.state g.streamInside) (d := 312) (w := 8) (by dsimp;decide) (by decide)
  simp only [Region.Contains,g.connection_nat] at hit
  have := g.slot
  have := g.conn
  rw [g.stream_nat] at ad
  exact if_neg (by simp only [ad];omega)

theorem blockAfterCounters (g : Geometry p b) (span : BlockSpan b x) (u v : Address) (n : Nat)
    (fit : d+8 ≤ 24) :
    wordAt (counters b m u v n) (blockPtr b x + BitVec.ofNat 64 d) =
      wordAt m (blockPtr b x + BitVec.ofNat 64 d) := by
  apply sameWord (subvalid g.state (span.valid g))
    (inside_offset (subvalid g.state (span.valid g)) (by dsimp;omega) (by decide))
  intro z hit
  have before := span.afterSlot
  have := g.slot
  have := g.conn
  simp only [Region.Contains,span.addr g] at hit
  have a : (b.stream+312).toNat = b.stream.toNat+312 :=
    offset_nat (subvalid g.state g.streamInside) (d := 312) (w := 8) (by dsimp;decide) (by decide)
  have c : (b.connection+2144).toNat = b.connection.toNat+2144 :=
    offset_nat (subvalid g.state g.connInside) (d := 2144) (w := 8) (by dsimp;decide) (by decide)
  rw [g.stream_nat] at a
  rw [g.connection_nat] at c
  unfold counters written HeapAlloc.Write.apply
  rw [if_neg (by simp only [c];omega),if_neg (by simp only [a];omega)]

end Quic.StreamTell.Registered
