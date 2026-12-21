import Expected.QuicStreamTellData

namespace Quic.StreamTell.Registered

open Quic.HeapAlloc (Heap Bytes Write)
open Quic.StreamFree (Layout)

def Matches (extent : Nat) (actual expected : Bytes) := ∀ i < extent, actual i = expected i

def put (m : Bytes) (offset : Nat) (value : Word) :=
  (Write.mk offset 8 value.toNat).apply m

def consume (l : Layout) (m : Bytes) (s : State) (n : Nat) :=
  let inc := BitVec.ofNat 64 n
  let cursor := put m (l.stream+312) (s.credit.stream.consumed+inc)
  put cursor (l.conn+2144) (s.credit.connection.consumed+inc)

def dropHead (l : Layout) (m : Bytes) (s : State) (xs : List Segment) (n : Nat) :=
  put (consume l m s n) (l.stream+304)
    (BitVec.ofNat 64 (StreamDropRx.first (xs.map Segment.block)))

def keepSuffix (l : Layout) (m : Bytes) (s : State) (x : Segment) (n : Nat) : Bytes :=
  let short := put (consume l m s n) (x.block+16) (BitVec.ofNat 64 (x.data.length-n))
  let move := put short (x.block+8) (BitVec.ofNat 64 (x.offset+n))
  let dst := x.block+24
  fun i => if dst ≤ i ∧ i < dst+(x.data.length-n) then move (i+n) else move i

def deliveredSize (q : Request) (s : State) (x : Segment) :=
  min x.data.length (room q s / 8 * 8 - 32)

/-- Exact effects on the state arena. A true continuation flag transfers
    control to the final-size test. Shortage and partial delivery return. -/
inductive ReceiveChanges (l : Layout) (extent : Nat) (q : Request) :
    Bytes → State → Bytes → State → Bool → Prop where
  | empty {m s} (queue : s.queue = []) : ReceiveChanges l extent q m s m s true
  | gap {m s x xs} (queue : s.queue = x::xs) (different : x.offset ≠ s.credit.stream.consumed.toNat) :
      ReceiveChanges l extent q m s m s true
  | short {m s x xs} (queue : s.queue = x::xs) (next : x.offset = s.credit.stream.consumed.toNat)
      (small : room q s < 40) : ReceiveChanges l extent q m s m s false
  | split {m s x xs n out} (queue : s.queue = x::xs) (next : x.offset = s.credit.stream.consumed.toNat)
      (enough : 40 ≤ room q s) (size : n = deliveredSize q s x) (lt : n < x.data.length)
      (effect : Matches extent out (keepSuffix l m s x n)) :
      ReceiveChanges l extent q m s out {takeData s x n with queue := retain x n :: xs} false
  | release {m s x xs n mid after out final more}
      (queue : s.queue = x::xs) (next : x.offset = s.credit.stream.consumed.toNat)
      (enough : 40 ≤ room q s) (size : n = deliveredSize q s x) (full : n = x.data.length)
      (unlink : Matches extent mid (dropHead l m s xs n))
      (heap : Heap mid extent) (live : ∃ a, HeapFree.allocatedBlock heap x.block = some a)
      (returned : Matches extent after (HeapFree.after heap x.block))
      (tail : ReceiveChanges l extent q after
        {takeData s x n with queue := xs, released := s.released ++ [x.block]} out final more) :
      ReceiveChanges l extent q m s out final more

end Quic.StreamTell.Registered
