import Proofs.QuicStreamTellHeapFacts
import Proofs.QuicStreamTellDataList
import Proofs.QuicStreamTellCounters

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (written wordAt)

def received (s : State) (x : Segment) (xs : List Segment) (n : Nat) : State :=
  let t := takeData s x n
  {t with queue := xs, released := t.released ++ [x.block]}

def counted (b : Buffers) (m : Bytes) (q : Request) (s : State) (x : Segment) :=
  let n := selectedSize q s x
  counters b (dataMemory b m q s.count n x) s.credit.stream.consumed s.credit.connection.consumed n

def detached (b : Buffers) (m : Bytes) (q : Request) (s : State) (x : Segment) (xs : List Segment) :=
  written (counted b m q s x) (b.stream+304) (BitVec.ofNat 64 (firstBlock xs))

variable {p : Profile} {b : Buffers} {m initial : Bytes} {q : Request} {s : State} {x : Segment}
    {xs : List Segment} {start : Nat}

theorem countedLink (g : Geometry p b) (lst : PublishedList b initial m start q s)
    (span : BlockSpan b x) (enough : 40 ≤ room q s) (positive : 0 < x.data.length)
    (link : HeapAlloc.readLE (localBytes b m) x.block 8 = firstBlock xs) :
    wordAt (counted b m q s x) (blockPtr b x) = BitVec.ofNat 64 (firstBlock xs) := by
  have rd := span.field g (d := 0) (by decide)
  have ready := lst.source.dataReady lst.aligned enough x.data.length
  have em := ready.dataFrame g q x (selectedBounds enough positive).1
  have before := (Installed.start p b m).blockWord g span (d := 0) (by decide)
  have eq := (blockAfterCounters (m := dataMemory b m q s.count (selectedSize q s x) x)
    g span s.credit.stream.consumed s.credit.connection.consumed (selectedSize q s x)
    (d := 0) (by decide)).trans ((sameWord g.state rd (em.state g)).trans before)
  simpa [read64At,link,counted] using eq

end Quic.StreamTell.Registered
