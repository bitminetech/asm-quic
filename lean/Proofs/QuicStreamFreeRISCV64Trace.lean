import Proofs.QuicStreamFreeRefinement
import Proofs.QuicHeapFreeRISCV64
import Expected.QuicStreamFreeRISCV64

namespace Quic.StreamFree.RISCV64

open Quic.Baseline Quic.HeapAlloc
open Quic.HeapFree (allocatedBlock)
open Quic.HeapFree.Registered (Event)
open Quic.StreamFree.Registered

abbrev HeapArgs := Quic.HeapFree.Registered.Buffers

def frameBase (p : Buffers) := p.sp - 144
def inputCell (p : Buffers) := frameBase p + 112
def outputCell (p : Buffers) := frameBase p + 120
def releaseCell (p : Buffers) := frameBase p + 128

def position (p : Buffers) : Phase → Address
  | .enter => p.entry
  | .loop false => p.entry + 54
  | .loop true => p.entry + 84
  | .index => p.entry + 114
  | .seek _ => p.entry + 160
  | .unlinked => p.entry + 202
  | .returned => p.ret

def heapArgs (p : Buffers) (rx : Bool) : HeapArgs :=
  ⟨p.heapEntry, p.state, releaseCell p, p.sp - 144,
    p.entry + (if rx then 112 else 82), p.extent⟩

def ReleaseLog (p : HeapArgs) (off : Nat) (sh : Shape) (es : List Event) : Prop :=
  ∃ (m : Bytes) (h : Heap m p.extent) (b : Block),
    shape h = sh ∧ allocatedBlock h off = some b ∧ es = Quic.HeapFree.RISCV64.releaseTrace p h b

noncomputable def heapLog (p : HeapArgs) (off : Nat) (sh : Shape) : List Event := by
  classical
  exact if ok : ∃ es, ReleaseLog p off sh es then Classical.choose ok else []

theorem heapLog_eq {p : HeapArgs} {off : Nat} {m : Bytes} {h : Heap m p.extent} {b : Block}
    (pick : allocatedBlock h off = some b) :
    heapLog p off (shape h) = Quic.HeapFree.RISCV64.releaseTrace p h b := by
  have ok : ∃ es, ReleaseLog p off (shape h) es := ⟨_, m, h, b, rfl, pick, rfl⟩
  unfold heapLog
  rw [dif_pos ok]
  obtain ⟨other, k, c, eq, found, logEq⟩ := Classical.choose_spec ok
  have same := same_shape.mp eq
  rw [logEq, same.anchor found pick]
  unfold Quic.HeapFree.RISCV64.releaseTrace
  simp only [same.start, same.top, same.lists,
    Quic.HeapFree.RISCV64.loop_topology _ _ _ same.blocks,
    Quic.HeapFree.RISCV64.coalesce_topology k h same.blocks]

def stateAt (p : Buffers) (offset : Nat) := p.state + BitVec.ofNat 64 offset

def connLog (p : Buffers) (l : Layout) : List Event :=
  [⟨p.connEntry + 0, 4, [(.read, stateAt p l.stream + 8, 8)]⟩,
   ⟨p.connEntry + 2, 2, [(.read, p.state + 912, 8)]⟩,
   ⟨p.connEntry + 4, 4, []⟩,
   ⟨p.connEntry + 8, 4, []⟩,
   ⟨p.connEntry + 12, 4, []⟩,
   ⟨p.connEntry + 14, 2, []⟩,
   ⟨p.connEntry + 16, 4, [(.write, outputCell p, 8)]⟩,
   ⟨p.connEntry + 18, 2, []⟩,
   ⟨p.connEntry + 20, 4, []⟩]

def indexLog (p : Buffers) : List Event :=
  [⟨p.indexEntry + 0, 4, [(.read, inputCell p, 8)]⟩,
   ⟨p.indexEntry + 2, 2, [(.read, p.state + 928, 8)]⟩,
   ⟨p.indexEntry + 4, 4, []⟩,
   ⟨p.indexEntry + 6, 4, []⟩,
   ⟨p.indexEntry + 10, 4, []⟩,
   ⟨p.indexEntry + 14, 4, []⟩,
   ⟨p.indexEntry + 18, 2, []⟩,
   ⟨p.indexEntry + 20, 4, [(.write, outputCell p, 8)]⟩,
   ⟨p.indexEntry + 22, 2, []⟩,
   ⟨p.indexEntry + 24, 4, []⟩]

def slotLog (p : Buffers) : List Event :=
  [⟨p.slotEntry + 0, 4, [(.read, inputCell p, 8)]⟩,
   ⟨p.slotEntry + 2, 2, [(.read, p.state + 928, 8)]⟩,
   ⟨p.slotEntry + 4, 4, []⟩,
   ⟨p.slotEntry + 8, 4, []⟩,
   ⟨p.slotEntry + 12, 4, []⟩,
   ⟨p.slotEntry + 14, 2, [(.write, outputCell p, 8)]⟩,
   ⟨p.slotEntry + 16, 4, []⟩,
   ⟨p.slotEntry + 18, 2, []⟩]

def openLog (p : Buffers) : List Event :=
  [⟨p.entry + 0, 4, []⟩,
   ⟨p.entry + 2, 2, [(.write, frameBase p + 0, 8)]⟩,
   ⟨p.entry + 4, 4, [(.write, frameBase p + 8, 8)]⟩,
   ⟨p.entry + 6, 2, [(.write, frameBase p + 16, 8)]⟩,
   ⟨p.entry + 8, 4, [(.write, frameBase p + 24, 8)]⟩,
   ⟨p.entry + 10, 2, [(.write, frameBase p + 32, 8)]⟩,
   ⟨p.entry + 12, 4, [(.write, frameBase p + 40, 8)]⟩,
   ⟨p.entry + 14, 2, [(.write, frameBase p + 48, 8)]⟩,
   ⟨p.entry + 16, 4, [(.write, frameBase p + 56, 8)]⟩,
   ⟨p.entry + 18, 2, [(.write, frameBase p + 64, 8)]⟩,
   ⟨p.entry + 20, 4, [(.write, frameBase p + 72, 8)]⟩,
   ⟨p.entry + 22, 2, [(.write, frameBase p + 80, 8)]⟩,
   ⟨p.entry + 24, 4, [(.write, frameBase p + 88, 8)]⟩,
   ⟨p.entry + 26, 2, [(.write, frameBase p + 96, 8)]⟩,
   ⟨p.entry + 28, 4, []⟩,
   ⟨p.entry + 30, 2, [(.read, p.offset, 8)]⟩,
   ⟨p.entry + 32, 4, []⟩,
   ⟨p.entry + 34, 2, []⟩,
   ⟨p.entry + 36, 4, []⟩,
   ⟨p.entry + 38, 4, []⟩,
   ⟨p.entry + 42, 2, []⟩,
   ⟨p.entry + 44, 4, []⟩]

def enteredLog (p : Buffers) : List Event :=
  [⟨p.entry + 48, 4, [(.read, outputCell p, 8)]⟩,
   ⟨p.entry + 50, 2, []⟩,
   ⟨p.entry + 52, 4, []⟩]

def sendTest (p : Buffers) (l : Layout) : List Event :=
  [⟨p.entry + 54, 4, [(.read, stateAt p l.stream + 72, 8)]⟩,
   ⟨p.entry + 58, 2, []⟩]

def sendRelease (p : Buffers) (l : Layout) (off : Nat) : List Event :=
  [⟨p.entry + 60, 4, []⟩,
   ⟨p.entry + 64, 4, [(.read, stateAt p off, 8)]⟩,
   ⟨p.entry + 68, 4, [(.write, stateAt p l.stream + 72, 8)]⟩,
   ⟨p.entry + 72, 4, [(.write, releaseCell p, 8)]⟩,
   ⟨p.entry + 74, 2, []⟩,
   ⟨p.entry + 76, 4, []⟩,
   ⟨p.entry + 78, 4, []⟩]

def sendBack (p : Buffers) : List Event :=
  [⟨p.entry + 82, 2, []⟩]

def receiveTest (p : Buffers) (l : Layout) : List Event :=
  [⟨p.entry + 84, 4, [(.read, stateAt p l.stream + 304, 8)]⟩,
   ⟨p.entry + 88, 4, []⟩]

def receiveRelease (p : Buffers) (l : Layout) (off : Nat) : List Event :=
  [⟨p.entry + 90, 4, []⟩,
   ⟨p.entry + 94, 4, [(.read, stateAt p off, 8)]⟩,
   ⟨p.entry + 98, 4, [(.write, stateAt p l.stream + 304, 8)]⟩,
   ⟨p.entry + 102, 2, [(.write, releaseCell p, 8)]⟩,
   ⟨p.entry + 104, 4, []⟩,
   ⟨p.entry + 106, 2, []⟩,
   ⟨p.entry + 108, 4, []⟩]

def receiveBack (p : Buffers) : List Event :=
  [⟨p.entry + 112, 4, []⟩]

def reverseLog (p : Buffers) : List Event :=
  [⟨p.entry + 114, 4, []⟩,
   ⟨p.entry + 118, 2, [(.write, inputCell p, 8)]⟩,
   ⟨p.entry + 120, 4, []⟩,
   ⟨p.entry + 124, 4, []⟩,
   ⟨p.entry + 126, 2, []⟩,
   ⟨p.entry + 128, 4, []⟩]

def compareLog (p : Buffers) (l : Layout) : List Event :=
  [⟨p.entry + 132, 4, [(.read, outputCell p, 8)]⟩,
   ⟨p.entry + 134, 4, []⟩,
   ⟨p.entry + 138, 4, [(.read, stateAt p l.conn + 2184, 8)]⟩,
   ⟨p.entry + 142, 4, []⟩]

def replaceHead (p : Buffers) (l : Layout) : List Event :=
  [⟨p.entry + 146, 4, [(.read, stateAt p l.stream + 24, 8)]⟩,
   ⟨p.entry + 150, 4, []⟩,
   ⟨p.entry + 154, 4, [(.write, stateAt p l.conn + 2184, 8)]⟩,
   ⟨p.entry + 158, 2, []⟩]

def seekLog (p : Buffers) : List Event :=
  [⟨p.entry + 160, 4, []⟩,
   ⟨p.entry + 162, 4, []⟩,
   ⟨p.entry + 166, 2, []⟩,
   ⟨p.entry + 168, 4, [(.write, inputCell p, 8)]⟩,
   ⟨p.entry + 170, 4, []⟩,
   ⟨p.entry + 174, 2, []⟩,
   ⟨p.entry + 176, 4, []⟩,
   ⟨p.entry + 178, 4, []⟩]

def nextLog (p : Buffers) (l : Layout) (i : Nat) : List Event :=
  [⟨p.entry + 182, 2, [(.read, outputCell p, 8)]⟩,
   ⟨p.entry + 184, 4, []⟩,
   ⟨p.entry + 186, 4, [(.read, stateAt p (l.slot i) + 24, 8)]⟩,
   ⟨p.entry + 190, 4, []⟩]

def replaceNext (p : Buffers) (l : Layout) (i : Nat) : List Event :=
  [⟨p.entry + 194, 4, [(.read, stateAt p l.stream + 24, 8)]⟩,
   ⟨p.entry + 198, 4, [(.write, stateAt p (l.slot i) + 24, 8)]⟩]

def epilogue (p : Buffers) (l : Layout) : List Event :=
  [⟨p.entry + 202, 4, [(.write, stateAt p l.stream + 4, 4)]⟩,
   ⟨p.entry + 206, 2, []⟩,
   ⟨p.entry + 208, 4, [(.read, frameBase p + 0, 8)]⟩,
   ⟨p.entry + 210, 2, [(.read, frameBase p + 8, 8)]⟩,
   ⟨p.entry + 212, 4, [(.read, frameBase p + 16, 8)]⟩,
   ⟨p.entry + 214, 2, [(.read, frameBase p + 24, 8)]⟩,
   ⟨p.entry + 216, 4, [(.read, frameBase p + 32, 8)]⟩,
   ⟨p.entry + 218, 2, [(.read, frameBase p + 40, 8)]⟩,
   ⟨p.entry + 220, 4, [(.read, frameBase p + 48, 8)]⟩,
   ⟨p.entry + 222, 2, [(.read, frameBase p + 56, 8)]⟩,
   ⟨p.entry + 224, 4, [(.read, frameBase p + 64, 8)]⟩,
   ⟨p.entry + 226, 2, [(.read, frameBase p + 72, 8)]⟩,
   ⟨p.entry + 228, 4, [(.read, frameBase p + 80, 8)]⟩,
   ⟨p.entry + 230, 2, [(.read, frameBase p + 88, 8)]⟩,
   ⟨p.entry + 232, 4, [(.read, frameBase p + 96, 8)]⟩,
   ⟨p.entry + 234, 2, []⟩,
   ⟨p.entry + 236, 4, []⟩]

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
      if j = l.index then replaceNext p l i else []
  | .clear => epilogue p l

end Quic.StreamFree.RISCV64
