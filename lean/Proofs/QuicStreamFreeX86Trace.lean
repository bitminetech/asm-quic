import Proofs.QuicStreamFreeRefinement
import Proofs.QuicHeapFreeX86
import Expected.QuicStreamFreeX86

namespace Quic.StreamFree.X86_64

open Quic.Baseline Quic.HeapAlloc
open Quic.HeapFree (allocatedBlock)
open Quic.HeapFree.Registered (Event)
open Quic.StreamFree.Registered

abbrev HeapArgs := Quic.HeapFree.Registered.Buffers

def frameBase (p : Buffers) := p.sp - 120
def inputCell (p : Buffers) := frameBase p + 32
def outputCell (p : Buffers) := frameBase p + 40
def releaseCell (p : Buffers) := frameBase p + 48

def position (p : Buffers) : Phase → Address
  | .enter => p.entry
  | .loop false => p.entry + 60
  | .loop true => p.entry + 97
  | .index => p.entry + 140
  | .seek _ => p.entry + 205
  | .unlinked => p.entry + 272
  | .returned => p.ret

def heapArgs (p : Buffers) (rx : Bool) : HeapArgs :=
  ⟨p.heapEntry, p.state, releaseCell p, p.sp - 128,
    p.entry + (if rx then 138 else 95), p.extent⟩

def ReleaseLog (p : HeapArgs) (off : Nat) (sh : Shape) (es : List Event) : Prop :=
  ∃ (m : Bytes) (h : Heap m p.extent) (b : Block),
    shape h = sh ∧ allocatedBlock h off = some b ∧ es = Quic.HeapFree.X86_64.releaseTrace p h b

noncomputable def heapLog (p : HeapArgs) (off : Nat) (sh : Shape) : List Event := by
  classical
  exact if ok : ∃ es, ReleaseLog p off sh es then Classical.choose ok else []

theorem heapLog_eq {p : HeapArgs} {off : Nat} {m : Bytes} {h : Heap m p.extent} {b : Block}
    (pick : allocatedBlock h off = some b) :
    heapLog p off (shape h) = Quic.HeapFree.X86_64.releaseTrace p h b := by
  have ok : ∃ es, ReleaseLog p off (shape h) es := ⟨_, m, h, b, rfl, pick, rfl⟩
  unfold heapLog
  rw [dif_pos ok]
  obtain ⟨other, k, c, eq, found, logEq⟩ := Classical.choose_spec ok
  have same := same_shape.mp eq
  rw [logEq, same.anchor found pick]
  unfold Quic.HeapFree.X86_64.releaseTrace
  simp only [same.start, same.top, same.lists,
    Quic.HeapFree.X86_64.loop_topology _ _ _ same.blocks,
    Quic.HeapFree.X86_64.coalesce_topology k h same.blocks]

def stateAt (p : Buffers) (offset : Nat) := p.state + BitVec.ofNat 64 offset

def connLog (p : Buffers) (l : Layout) : List Event :=
  [⟨p.connEntry + 0, 3, [(.read, stateAt p l.stream + 8, 8)]⟩,
   ⟨p.connEntry + 3, 7, []⟩,
   ⟨p.connEntry + 10, 3, [(.read, p.state + 912, 8)]⟩,
   ⟨p.connEntry + 13, 3, [(.write, outputCell p, 8)]⟩,
   ⟨p.connEntry + 16, 2, []⟩,
   ⟨p.connEntry + 18, 1, [(.read, p.sp - 128, 8)]⟩]

def indexLog (p : Buffers) : List Event :=
  [⟨p.indexEntry + 0, 3, [(.read, inputCell p, 8)]⟩,
   ⟨p.indexEntry + 3, 3, [(.read, p.state + 928, 8)]⟩,
   ⟨p.indexEntry + 6, 7, []⟩,
   ⟨p.indexEntry + 13, 4, []⟩,
   ⟨p.indexEntry + 17, 3, [(.write, outputCell p, 8)]⟩,
   ⟨p.indexEntry + 20, 2, []⟩,
   ⟨p.indexEntry + 22, 1, [(.read, p.sp - 128, 8)]⟩]

def slotLog (p : Buffers) : List Event :=
  [⟨p.slotEntry + 0, 3, [(.read, inputCell p, 8)]⟩,
   ⟨p.slotEntry + 3, 4, []⟩,
   ⟨p.slotEntry + 7, 4, []⟩,
   ⟨p.slotEntry + 11, 4, []⟩,
   ⟨p.slotEntry + 15, 3, [(.read, p.state + 928, 8)]⟩,
   ⟨p.slotEntry + 18, 3, [(.write, outputCell p, 8)]⟩,
   ⟨p.slotEntry + 21, 2, []⟩,
   ⟨p.slotEntry + 23, 1, [(.read, p.sp - 128, 8)]⟩]

def openLog (p : Buffers) : List Event :=
  [⟨p.entry + 0, 1, [(.write, p.sp - 8, 8)]⟩,
   ⟨p.entry + 1, 1, [(.write, p.sp - 16, 8)]⟩,
   ⟨p.entry + 2, 2, [(.write, p.sp - 24, 8)]⟩,
   ⟨p.entry + 4, 2, [(.write, p.sp - 32, 8)]⟩,
   ⟨p.entry + 6, 2, [(.write, p.sp - 40, 8)]⟩,
   ⟨p.entry + 8, 2, [(.write, p.sp - 48, 8)]⟩,
   ⟨p.entry + 10, 4, []⟩,
   ⟨p.entry + 14, 3, []⟩,
   ⟨p.entry + 17, 3, [(.read, p.offset, 8)]⟩,
   ⟨p.entry + 20, 4, []⟩,
   ⟨p.entry + 24, 3, []⟩,
   ⟨p.entry + 27, 4, []⟩,
   ⟨p.entry + 31, 7, []⟩,
   ⟨p.entry + 38, 5, []⟩,
   ⟨p.entry + 43, 5, [(.write, p.sp - 128, 8)]⟩]

def enteredLog (p : Buffers) : List Event :=
  [⟨p.entry + 48, 5, [(.read, outputCell p, 8)]⟩,
   ⟨p.entry + 53, 4, []⟩,
   ⟨p.entry + 57, 3, []⟩]

def sendTest (p : Buffers) (l : Layout) : List Event :=
  [⟨p.entry + 60, 4, [(.read, stateAt p l.stream + 72, 8)]⟩,
   ⟨p.entry + 64, 3, []⟩,
   ⟨p.entry + 67, 2, []⟩]

def sendRelease (p : Buffers) (l : Layout) (off : Nat) : List Event :=
  [⟨p.entry + 69, 4, [(.read, stateAt p off, 8)]⟩,
   ⟨p.entry + 73, 4, [(.write, stateAt p l.stream + 72, 8)]⟩,
   ⟨p.entry + 77, 5, [(.write, releaseCell p, 8)]⟩,
   ⟨p.entry + 82, 5, []⟩,
   ⟨p.entry + 87, 3, []⟩,
   ⟨p.entry + 90, 5, [(.write, p.sp - 128, 8)]⟩]

def sendBack (p : Buffers) : List Event :=
  [⟨p.entry + 95, 2, []⟩]

def receiveTest (p : Buffers) (l : Layout) : List Event :=
  [⟨p.entry + 97, 7, [(.read, stateAt p l.stream + 304, 8)]⟩,
   ⟨p.entry + 104, 3, []⟩,
   ⟨p.entry + 107, 2, []⟩]

def receiveRelease (p : Buffers) (l : Layout) (off : Nat) : List Event :=
  [⟨p.entry + 109, 4, [(.read, stateAt p off, 8)]⟩,
   ⟨p.entry + 113, 7, [(.write, stateAt p l.stream + 304, 8)]⟩,
   ⟨p.entry + 120, 5, [(.write, releaseCell p, 8)]⟩,
   ⟨p.entry + 125, 5, []⟩,
   ⟨p.entry + 130, 3, []⟩,
   ⟨p.entry + 133, 5, [(.write, p.sp - 128, 8)]⟩]

def receiveBack (p : Buffers) : List Event :=
  [⟨p.entry + 138, 2, []⟩]

def reverseLog (p : Buffers) : List Event :=
  [⟨p.entry + 140, 3, []⟩,
   ⟨p.entry + 143, 3, []⟩,
   ⟨p.entry + 146, 5, [(.write, inputCell p, 8)]⟩,
   ⟨p.entry + 151, 7, []⟩,
   ⟨p.entry + 158, 5, []⟩,
   ⟨p.entry + 163, 5, []⟩,
   ⟨p.entry + 168, 5, [(.write, p.sp - 128, 8)]⟩]

def compareLog (p : Buffers) (l : Layout) : List Event :=
  [⟨p.entry + 173, 5, [(.read, outputCell p, 8)]⟩,
   ⟨p.entry + 178, 8, [(.read, stateAt p l.conn + 2184, 8)]⟩,
   ⟨p.entry + 186, 3, []⟩,
   ⟨p.entry + 189, 2, []⟩]

def replaceHead (p : Buffers) (l : Layout) : List Event :=
  [⟨p.entry + 191, 4, [(.read, stateAt p l.stream + 24, 8)]⟩,
   ⟨p.entry + 195, 8, [(.write, stateAt p l.conn + 2184, 8)]⟩,
   ⟨p.entry + 203, 2, []⟩]

def seekLog (p : Buffers) : List Event :=
  [⟨p.entry + 205, 4, []⟩,
   ⟨p.entry + 209, 2, []⟩,
   ⟨p.entry + 211, 3, []⟩,
   ⟨p.entry + 214, 5, [(.write, inputCell p, 8)]⟩,
   ⟨p.entry + 219, 7, []⟩,
   ⟨p.entry + 226, 5, []⟩,
   ⟨p.entry + 231, 5, []⟩,
   ⟨p.entry + 236, 5, [(.write, p.sp - 128, 8)]⟩]

def nextLog (p : Buffers) (l : Layout) (i : Nat) : List Event :=
  [⟨p.entry + 241, 5, [(.read, outputCell p, 8)]⟩,
   ⟨p.entry + 246, 4, []⟩,
   ⟨p.entry + 250, 4, [(.read, stateAt p (l.slot i) + 24, 8)]⟩,
   ⟨p.entry + 254, 3, []⟩,
   ⟨p.entry + 257, 2, []⟩]

def replaceNext (p : Buffers) (l : Layout) (i : Nat) : List Event :=
  [⟨p.entry + 264, 4, [(.read, stateAt p l.stream + 24, 8)]⟩,
   ⟨p.entry + 268, 4, [(.write, stateAt p (l.slot i) + 24, 8)]⟩]

def retryLog (p : Buffers) : List Event :=
  [⟨p.entry + 259, 3, []⟩,
   ⟨p.entry + 262, 2, []⟩]

def epilogue (p : Buffers) (l : Layout) : List Event :=
  [⟨p.entry + 272, 7, [(.write, stateAt p l.stream + 4, 4)]⟩,
   ⟨p.entry + 279, 2, []⟩,
   ⟨p.entry + 281, 4, []⟩,
   ⟨p.entry + 285, 2, [(.read, p.sp - 48, 8)]⟩,
   ⟨p.entry + 287, 2, [(.read, p.sp - 40, 8)]⟩,
   ⟨p.entry + 289, 2, [(.read, p.sp - 32, 8)]⟩,
   ⟨p.entry + 291, 2, [(.read, p.sp - 24, 8)]⟩,
   ⟨p.entry + 293, 1, [(.read, p.sp - 16, 8)]⟩,
   ⟨p.entry + 294, 1, [(.read, p.sp - 8, 8)]⟩,
   ⟨p.entry + 295, 1, [(.read, p.sp, 8)]⟩]

noncomputable def trace (key : Public) (action : Action) : List Event :=
  let p := key.buffers
  let l := key.layout
  match action with
  | .enter => openLog p ++ connLog p l ++ enteredLog p
  | .empty rx => if rx then receiveTest p l else sendTest p l
  | .pop rx off sh =>
    (if rx then receiveTest p l ++ receiveRelease p l off else sendTest p l ++ sendRelease p l off) ++
      heapLog (heapArgs p rx) off sh ++ (if rx then receiveBack p else sendBack p)
  | .index head => reverseLog p ++ indexLog p ++ compareLog p l ++
      if head = l.index then replaceHead p l else []
  | .seek i j => seekLog p ++ slotLog p ++ nextLog p l i ++
      if j = l.index then replaceNext p l i else retryLog p
  | .clear => epilogue p l

end Quic.StreamFree.X86_64
