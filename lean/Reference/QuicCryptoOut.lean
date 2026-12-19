import Reference.QuicHeapAlloc
import Reference.QuicTlsAppend

namespace Quic.CryptoOut
open Quic.HeapAlloc (Bytes readLE Write)

/-- include/state.inc defines a 4096-byte block with a 16-byte heap header. -/
def room : Nat := 4080

structure Request where
  slot : Nat
  transcript : Nat
  count : Nat
  deriving DecidableEq

def request (input : Bytes) : Request :=
  ⟨readLE input 0 8, readLE input 8 8, readLE input 16 8⟩

structure Outcome where
  status : Nat
  state : Bytes

def readBlock (mem : Bytes) (start n : Nat) : List UInt8 :=
  List.ofFn fun i : Fin n => mem (start + i.val)

/-- Preserve the prefix and all capacity after the appended bytes. -/
def append (mem msg : Bytes) (base used n : Nat) : Bytes := fun i =>
  if base + used ≤ i ∧ i < base + used + n then msg (i - (base + used))
  else mem i

def store (mem : Bytes) (offset value : Nat) : Bytes :=
  (Write.mk offset 8 value).apply mem

def commit (mem msg : Bytes) (q : Request) (payload sentBytes used : Nat) : Bytes :=
  let recorded := append mem msg (q.transcript + 8) used q.count
  let counted := store recorded q.transcript (used + q.count)
  let queued := append counted msg payload sentBytes q.count
  store queued (q.slot + 8) (sentBytes + q.count)

/-- Both capacities use mathematical addition. The send count of an absent
buffer is irrelevant. Allocation and both appends form a single operation. -/
def reference (mem msg : Bytes) (q : Request) : Outcome :=
  let used := readLE mem q.transcript 8
  let payload := readLE mem q.slot 8
  let queued := if payload = 0 then 0 else readLE mem (q.slot + 8) 8
  if used + q.count ≤ TlsAppend.capacity ∧ queued + q.count ≤ room then
    if payload = 0 then
      let r := HeapAlloc.result mem room
      if r.payload = 0 then ⟨2, mem⟩
      else
        let installed := store (r.after mem) q.slot r.payload
        let reset := store (store installed (q.slot + 8) 0) (q.slot + 16) 0
        ⟨0, commit reset msg q r.payload 0 used⟩
    else ⟨0, commit mem msg q payload queued used⟩
  else ⟨1, mem⟩

end Quic.CryptoOut
