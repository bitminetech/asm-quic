import Expected.QuicHistoryReserveContract
import Proofs.QuicHeapAllocRebuild
import Proofs.QuicHistoryReserveReference
import Proofs.QuicHistoryReserveKeys

namespace Quic.HistoryReserve.Registered
open Quic.HeapAlloc
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

variable {a : Input} {base want order : Nat}


/-- Positions between basic blocks. The abstract memory is indexed separately.
The saved source differs from keptStart only on a zero-copy path. -/
inductive Phase where
  | start | nonzero | bounded | pressure | ring (i : Nat)
  | history (t i : Nat) | count | allocate | allocated
  | compare (dest cap : Nat)
  | setup (dest cap : Nat)
  | copying (dest cap i : Nat)
  | publishing (dest cap : Nat)
  | release | success | failure | returned (status : Nat)
  deriving DecidableEq

inductive Part where
  | start | heapSize | trailer | ringInit
  | ringNext (i : Nat) | ringEnd | ringFound (i : Nat)
  | older (i : Nat) | endHistory | cutoff (i : Nat)
  | count | allocate | returned
  | compare | setup | move (dest i : Nat) | finish
  | publish | release (base want order : Nat)
  | success | failure
  deriving DecidableEq

def Part.limit : Part → Nat
  | .allocate => 1440
  | .release .. => 2440
  | _ => 32

def charge (xs : List Part) := (xs.map Part.limit).sum

def series (f : Nat → Part) (i n : Nat) := (List.range' i n).map f

def Geometry.search (g : Geometry) :=
  let count := ringScan g.ring
  series .ringNext 0 count ++
    match cutoff g.ring with
    | none => [.ringEnd]
    | some t =>
      let n := beforeTime t g.times
      [.ringFound count] ++ series .older 0 n ++
        (if n = g.times.length then [.endHistory] else [.cutoff n])

def Geometry.transfer (g : Geometry) (d : Nat) :=
  [.compare] ++
    (if d = g.source then [] else [.setup] ++ series (.move d) 0 g.count ++ [.finish]) ++
    [.publish]

def Public.room (k : Public) :=
  if k.g.slots + k.g.count ≤ k.g.capacity then
    k.g.transfer k.g.old ++ [.success]
  else
    [.allocate,.returned] ++
      match k.pick with
      | none => [.failure]
      | some (want,order,base) =>
        k.g.transfer (k.g.heap.start+base+16) ++ [.release base want order,.success]

def Public.path (k : Public) : List Part :=
  let g := k.g
  [.start] ++
    if g.slots = 0 then [.success] else
    [.heapSize] ++
      if g.heap.bytes < g.slots then [.failure] else
      [.trailer] ++
        if g.times.length + g.slots ≤ g.capacity then [.success] else
        [.ringInit] ++ g.search ++ [.count] ++ k.room

def saved (l : Layout a) := (geometry l).source

inductive Move (l : Layout a) : Phase → Bytes → Part → Phase → Bytes → Prop where
  | zero (z : a.requestSlots = 0) : Move l .start a.readByte .start .success a.readByte
  | nonzero (nz : a.requestSlots ≠ 0) : Move l .start a.readByte .start .nonzero a.readByte
  | large (big : a.heap.bytes < a.requestSlots) :
      Move l .nonzero a.readByte .heapSize .failure a.readByte
  | bounded (small : a.requestSlots ≤ a.heap.bytes) :
      Move l .nonzero a.readByte .heapSize .bounded a.readByte
  | room (fits : ¬ pressure a) :
      Move l .bounded a.readByte .trailer .success a.readByte
  | full (tight : pressure a) :
      Move l .bounded a.readByte .trailer .pressure a.readByte
  | init : Move l .pressure a.readByte .ringInit (.ring 0) a.readByte
  | next {i : Nat} (hi : i < a.ring.length) (skip : qualified a.ring[i] = false) :
      Move l (.ring i) a.readByte (.ringNext i) (.ring (i+1)) a.readByte
  | endRing (empty : cutoff a.ring = none) :
      Move l (.ring a.ring.length) a.readByte .ringEnd .count a.readByte
  | found {i : Nat} (hi : i < a.ring.length) (yes : qualified a.ring[i] = true) :
      Move l (.ring i) a.readByte (.ringFound i) (.history a.ring[i].time 0) a.readByte
  | older {t i : Nat} (hi : i < a.history.entries.length) (before : a.history.entries[i].time < t)
      (small : t < 2^64) :
      Move l (.history t i) a.readByte (.older i) (.history t (i+1)) a.readByte
  | endHistory {t : Nat} (hit : cutoff a.ring = some t)
      (skip : (geometry l).skipped = a.history.entries.length) :
      Move l (.history t a.history.entries.length) a.readByte .endHistory .count a.readByte
  | cutoff {i t : Nat} (hit : Registered.cutoff a.ring = some t) (hi : i < a.history.entries.length)
      (ge : t ≤ a.history.entries[i].time) (small : t < 2^64) (skip : (geometry l).skipped = i) :
      Move l (.history t i) a.readByte (.cutoff i) .count a.readByte
  | keep (small : a.requestSlots ≤ a.heap.bytes) (fits : ¬ needsReplacement a) :
      Move l .count a.readByte .count (.compare (payload a.historyBlock) a.history.capacity) a.readByte
  | grow (small : a.requestSlots ≤ a.heap.bytes) (need : needsReplacement a) :
      Move l .count a.readByte .count .allocate a.readByte
  | allocate (small : a.requestSlots ≤ a.heap.bytes) :
      Move l .allocate a.readByte .allocate .allocated ((response a).after a.readByte)
  | missed (no : selection l.resources = none) :
      Move l .allocated ((response a).after a.readByte) .returned .failure a.readByte
  | acquired {base want order : Nat} (ok : selection l.resources = some (want,order,base)) :
      Move l .allocated ((response a).after a.readByte) .returned
        (.compare (payload (some (blockFor a base want))) (payloadCapacity want))
        ((response a).after a.readByte)
  | skip {d c : Nat} {m : Bytes} (plan : CopyPlan a m d) (eq : d = saved l) :
      Move l (.compare d c) m .compare (.publishing d c) (compact a m d)
  | move {d c : Nat} {m : Bytes} (plan : CopyPlan a m d) (ne : d ≠ saved l) :
      Move l (.compare d c) m .compare (.setup d c) m
  | setup {d c : Nat} {m : Bytes} :
      Move l (.setup d c) m .setup (.copying d c 0) m
  | copy {d c i : Nat} {m : Bytes} (plan : CopyPlan a m d) (hi : i < (retained a).length) :
      Move l (.copying d c i) (progress a m d (24*i)) (.move d i)
        (.copying d c (i+1)) (progress a m d (24*(i+1)))
  | finish {d c : Nat} {m : Bytes} (plan : CopyPlan a m d) :
      Move l (.copying d c (retained a).length) (compact a m d) .finish
        (.publishing d c) (compact a m d)
  | publish {d c : Nat} {m : Bytes} (hd : d < 2^64) (hc : c < 2^64) :
      Move l (.publishing d c) (compact a m d) .publish
        (if d = payload a.historyBlock then .success else .release)
        (publish (compact a m d) (descriptor a l.cap) d c (retained a).length)
  | release {base want order : Nat} (ok : selection l.resources = some (want,order,base)) :
      Move l .release (Registered.acquired a l.cap base want) (.release base want order) .success
        (replacement l ok).bytes
  | success {m : Bytes} : Move l .success m .success (.returned 0) m
  | failure : Move l .failure a.readByte .failure (.returned 1) a.readByte

inductive Walk (l : Layout a) : Phase → Bytes → List Part → Phase → Bytes → Prop where
  | nil {s m} : Walk l s m [] s m
  | step {s m p s' m' ps t u} (head : Move l s m p s' m') (tail : Walk l s' m' ps t u) :
      Walk l s m (p::ps) t u

end Quic.HistoryReserve.Registered
