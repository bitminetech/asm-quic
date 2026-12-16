import Reference.QuicDropSpaceRecords
import Reference.QuicHeapFree
import Requirements.QuicSetLossTimerRFC9002

namespace Quic.DiscardSpace

open Quic.DropSpaceRecords (Bytes Request decode readWord writeWord spaceOffset)

/-- Byte equality is required throughout the independently established node
    extent. Storage outside it belongs to other loans. -/
def Same (n : Nat) (a b : Bytes) := ∀ i < n, a i = b i

def space (q : Request) := q.connection + spaceOffset q.space
def discarded (m : Bytes) (q : Request) := (readWord m (space q)).testBit 2
def mark (m : Bytes) (q : Request) := writeWord m (space q) 4
def send (m : Bytes) (q : Request) := readWord m (space q + 368)
def receive (m : Bytes) (q : Request) := readWord m (space q + 392)

/-- Use the partition at the instant of each release. Freeing the first
    buffer can change the order reached when freeing its buddy. -/
def Release (n : Nat) (m : Bytes) (p : Nat) (out : Bytes) : Prop :=
  ∃ h : HeapAlloc.Heap m n,
    (p = 0 ∨ ∃ block, HeapFree.allocatedBlock h p = some block) ∧
    Same n out (HeapFree.after h p)

def noneWord : Nat := 2^64 - 1

/-- Discard the CRYPTO allocations, send cursors and delayed ACK state.
    The received packet ranges and largest acknowledged PN are retained. -/
def clear (m : Bytes) (q : Request) : Bytes :=
  let s := space q
  let m := writeWord m (s + 368) 0
  let m := writeWord m (s + 392) 0
  let m := writeWord m (s + 376) 0
  let m := writeWord m (s + 384) 0
  let m := writeWord m (s + 40) 0
  let m := writeWord m (s + 48) noneWord
  let m := writeWord m (s + 56) noneWord
  let m := writeWord m (s + 64) noneWord
  writeWord m (q.connection + 2296) 0

def timerInput (m : Bytes) (c : Nat) : SetLossTimer.RFC9002.Inputs :=
  SetLossTimer.RFC9002.inputsAt (fun a => BitVec.ofNat 64 (readWord m a.toNat))
    (BitVec.ofNat 64 c) 208

def rearm (m : Bytes) (c : Nat) : Bytes :=
  let deadline := (SetLossTimer.RFC9002.reference (timerInput m c)).2
  writeWord m (c + 2304) deadline.toNat

/-- RFC 9001 §4.9 and RFC 9002 §§6.2.2 and 6.4. A repeated discard
    preserves the entire arena. A first discard removes the space from
    recovery before recomputing the loss timer with zero PTO backoff. -/
inductive Result (n : Nat) (m arg : Bytes) : Bytes → Prop where
  | already {out}
      (wasDiscarded : discarded m (decode arg) = true)
      (unchanged : Same n out m) : Result n m arg out
  | discard {marked retired sent released cleared out}
      (live : discarded m (decode arg) = false)
      (flag : Same n marked (mark m (decode arg)))
      (remove : Same n retired (DropSpaceRecords.run marked arg).1)
      (tx : Release n retired (send m (decode arg)) sent)
      (rx : Release n sent (receive m (decode arg)) released)
      (reset : Same n cleared (clear released (decode arg)))
      (timer : Same n out (rearm cleared (decode arg).connection)) :
      Result n m arg out

def status : BitVec 64 := 0

end Quic.DiscardSpace
