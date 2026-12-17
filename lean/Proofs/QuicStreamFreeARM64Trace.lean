import Proofs.QuicStreamFreeRefinement
import Proofs.QuicHeapFreeARM64
import Expected.QuicStreamFreeARM64

namespace Quic.StreamFree.ARM64

open Quic.Baseline Quic.HeapAlloc
open Quic.HeapFree (allocatedBlock)
open Quic.HeapFree.Registered (Event)
open Quic.StreamFree.Registered

abbrev HeapArgs := Quic.HeapFree.Registered.Buffers

def frameBase (p : Buffers) := p.sp - 128
def inputCell (p : Buffers) := frameBase p + 96
def outputCell (p : Buffers) := frameBase p + 104
def releaseCell (p : Buffers) := frameBase p + 112

def position (p : Buffers) : Phase → Address
  | .enter => p.entry
  | .loop false => p.entry + 68
  | .loop true => p.entry + 108
  | .index => p.entry + 148
  | .seek _ => p.entry + 200
  | .unlinked => p.entry + 260
  | .returned => p.ret

def heapArgs (p : Buffers) (rx : Bool) : HeapArgs :=
  ⟨p.heapEntry, p.state, releaseCell p, p.sp - 128,
    p.entry + (if rx then 144 else 104), p.extent⟩

def ReleaseLog (p : HeapArgs) (off : Nat) (sh : Shape) (es : List Event) : Prop :=
  ∃ (m : Bytes) (h : Heap m p.extent) (b : Block),
    shape h = sh ∧ allocatedBlock h off = some b ∧ es = Quic.HeapFree.ARM64.releaseTrace p h b

noncomputable def heapLog (p : HeapArgs) (off : Nat) (sh : Shape) : List Event := by
  classical
  exact if ok : ∃ es, ReleaseLog p off sh es then Classical.choose ok else []

theorem heapLog_eq {p : HeapArgs} {off : Nat} {m : Bytes} {h : Heap m p.extent} {b : Block}
    (pick : allocatedBlock h off = some b) :
    heapLog p off (shape h) = Quic.HeapFree.ARM64.releaseTrace p h b := by
  have ok : ∃ es, ReleaseLog p off (shape h) es := ⟨_, m, h, b, rfl, pick, rfl⟩
  unfold heapLog
  rw [dif_pos ok]
  obtain ⟨other, k, c, eq, found, logEq⟩ := Classical.choose_spec ok
  have same := same_shape.mp eq
  rw [logEq, same.anchor found pick]
  unfold Quic.HeapFree.ARM64.releaseTrace
  simp only [same.start, same.top, same.lists,
    Quic.HeapFree.ARM64.loop_topology _ _ _ same.blocks,
    Quic.HeapFree.ARM64.coalesce_topology k h same.blocks]

def stateAt (p : Buffers) (offset : Nat) := p.state + BitVec.ofNat 64 offset

def connLog (p : Buffers) (l : Layout) : List Event :=
  [⟨p.connEntry + 0, 4, [(.read, stateAt p l.stream + 8, 8)]⟩,
   ⟨p.connEntry + 4, 4, [(.read, p.state + 912, 8)]⟩,
   ⟨p.connEntry + 8, 4, []⟩,
   ⟨p.connEntry + 12, 4, []⟩,
   ⟨p.connEntry + 16, 4, []⟩,
   ⟨p.connEntry + 20, 4, [(.write, outputCell p, 8)]⟩,
   ⟨p.connEntry + 24, 4, []⟩,
   ⟨p.connEntry + 28, 4, []⟩]

def indexLog (p : Buffers) : List Event :=
  [⟨p.indexEntry + 0, 4, [(.read, inputCell p, 8)]⟩,
   ⟨p.indexEntry + 4, 4, [(.read, p.state + 928, 8)]⟩,
   ⟨p.indexEntry + 8, 4, []⟩,
   ⟨p.indexEntry + 12, 4, []⟩,
   ⟨p.indexEntry + 16, 4, []⟩,
   ⟨p.indexEntry + 20, 4, []⟩,
   ⟨p.indexEntry + 24, 4, []⟩,
   ⟨p.indexEntry + 28, 4, [(.write, outputCell p, 8)]⟩,
   ⟨p.indexEntry + 32, 4, []⟩,
   ⟨p.indexEntry + 36, 4, []⟩]

def slotLog (p : Buffers) : List Event :=
  [⟨p.slotEntry + 0, 4, [(.read, inputCell p, 8)]⟩,
   ⟨p.slotEntry + 4, 4, [(.read, p.state + 928, 8)]⟩,
   ⟨p.slotEntry + 8, 4, []⟩,
   ⟨p.slotEntry + 12, 4, []⟩,
   ⟨p.slotEntry + 16, 4, []⟩,
   ⟨p.slotEntry + 20, 4, [(.write, outputCell p, 8)]⟩,
   ⟨p.slotEntry + 24, 4, []⟩,
   ⟨p.slotEntry + 28, 4, []⟩]

def openLog (p : Buffers) : List Event :=
  [⟨p.entry + 0, 4, [(.write, frameBase p + 0, 16)]⟩,
   ⟨p.entry + 4, 4, []⟩,
   ⟨p.entry + 8, 4, [(.write, frameBase p + 16, 16)]⟩,
   ⟨p.entry + 12, 4, [(.write, frameBase p + 32, 16)]⟩,
   ⟨p.entry + 16, 4, [(.write, frameBase p + 48, 16)]⟩,
   ⟨p.entry + 20, 4, [(.write, frameBase p + 64, 16)]⟩,
   ⟨p.entry + 24, 4, [(.write, frameBase p + 80, 16)]⟩,
   ⟨p.entry + 28, 4, []⟩,
   ⟨p.entry + 32, 4, [(.read, p.offset, 8)]⟩,
   ⟨p.entry + 36, 4, []⟩,
   ⟨p.entry + 40, 4, []⟩,
   ⟨p.entry + 44, 4, []⟩,
   ⟨p.entry + 48, 4, []⟩,
   ⟨p.entry + 52, 4, []⟩]

def enteredLog (p : Buffers) : List Event :=
  [⟨p.entry + 56, 4, [(.read, outputCell p, 8)]⟩,
   ⟨p.entry + 60, 4, []⟩,
   ⟨p.entry + 64, 4, []⟩]

def sendTest (p : Buffers) (l : Layout) : List Event :=
  [⟨p.entry + 68, 4, [(.read, stateAt p l.stream + 72, 8)]⟩,
   ⟨p.entry + 72, 4, []⟩]

def sendRelease (p : Buffers) (l : Layout) (off : Nat) : List Event :=
  [⟨p.entry + 76, 4, []⟩,
   ⟨p.entry + 80, 4, [(.read, stateAt p off, 8)]⟩,
   ⟨p.entry + 84, 4, [(.write, stateAt p l.stream + 72, 8)]⟩,
   ⟨p.entry + 88, 4, [(.write, releaseCell p, 8)]⟩,
   ⟨p.entry + 92, 4, []⟩,
   ⟨p.entry + 96, 4, []⟩,
   ⟨p.entry + 100, 4, []⟩]

def sendBack (p : Buffers) : List Event :=
  [⟨p.entry + 104, 4, []⟩]

def receiveTest (p : Buffers) (l : Layout) : List Event :=
  [⟨p.entry + 108, 4, [(.read, stateAt p l.stream + 304, 8)]⟩,
   ⟨p.entry + 112, 4, []⟩]

def receiveRelease (p : Buffers) (l : Layout) (off : Nat) : List Event :=
  [⟨p.entry + 116, 4, []⟩,
   ⟨p.entry + 120, 4, [(.read, stateAt p off, 8)]⟩,
   ⟨p.entry + 124, 4, [(.write, stateAt p l.stream + 304, 8)]⟩,
   ⟨p.entry + 128, 4, [(.write, releaseCell p, 8)]⟩,
   ⟨p.entry + 132, 4, []⟩,
   ⟨p.entry + 136, 4, []⟩,
   ⟨p.entry + 140, 4, []⟩]

def receiveBack (p : Buffers) : List Event :=
  [⟨p.entry + 144, 4, []⟩]

def reverseLog (p : Buffers) : List Event :=
  [⟨p.entry + 148, 4, []⟩,
   ⟨p.entry + 152, 4, [(.write, inputCell p, 8)]⟩,
   ⟨p.entry + 156, 4, []⟩,
   ⟨p.entry + 160, 4, []⟩,
   ⟨p.entry + 164, 4, []⟩,
   ⟨p.entry + 168, 4, []⟩]

def compareLog (p : Buffers) (l : Layout) : List Event :=
  [⟨p.entry + 172, 4, [(.read, outputCell p, 8)]⟩,
   ⟨p.entry + 176, 4, [(.read, stateAt p l.conn + 2184, 8)]⟩,
   ⟨p.entry + 180, 4, []⟩,
   ⟨p.entry + 184, 4, []⟩]

def replaceHead (p : Buffers) (l : Layout) : List Event :=
  [⟨p.entry + 188, 4, [(.read, stateAt p l.stream + 24, 8)]⟩,
   ⟨p.entry + 192, 4, [(.write, stateAt p l.conn + 2184, 8)]⟩,
   ⟨p.entry + 196, 4, []⟩]

def seekLog (p : Buffers) : List Event :=
  [⟨p.entry + 200, 4, []⟩,
   ⟨p.entry + 204, 4, []⟩,
   ⟨p.entry + 208, 4, []⟩,
   ⟨p.entry + 212, 4, [(.write, inputCell p, 8)]⟩,
   ⟨p.entry + 216, 4, []⟩,
   ⟨p.entry + 220, 4, []⟩,
   ⟨p.entry + 224, 4, []⟩,
   ⟨p.entry + 228, 4, []⟩]

def nextLog (p : Buffers) (l : Layout) (i : Nat) : List Event :=
  [⟨p.entry + 232, 4, [(.read, outputCell p, 8)]⟩,
   ⟨p.entry + 236, 4, []⟩,
   ⟨p.entry + 240, 4, [(.read, stateAt p (l.slot i) + 24, 8)]⟩,
   ⟨p.entry + 244, 4, []⟩,
   ⟨p.entry + 248, 4, []⟩]

def replaceNext (p : Buffers) (l : Layout) (i : Nat) : List Event :=
  [⟨p.entry + 252, 4, [(.read, stateAt p l.stream + 24, 8)]⟩,
   ⟨p.entry + 256, 4, [(.write, stateAt p (l.slot i) + 24, 8)]⟩]

def epilogue (p : Buffers) (l : Layout) : List Event :=
  [⟨p.entry + 260, 4, [(.write, stateAt p l.stream + 4, 4)]⟩,
   ⟨p.entry + 264, 4, []⟩,
   ⟨p.entry + 268, 4, [(.read, frameBase p + 80, 16)]⟩,
   ⟨p.entry + 272, 4, [(.read, frameBase p + 64, 16)]⟩,
   ⟨p.entry + 276, 4, [(.read, frameBase p + 48, 16)]⟩,
   ⟨p.entry + 280, 4, [(.read, frameBase p + 32, 16)]⟩,
   ⟨p.entry + 284, 4, [(.read, frameBase p + 16, 16)]⟩,
   ⟨p.entry + 288, 4, [(.read, frameBase p + 0, 16)]⟩,
   ⟨p.entry + 292, 4, []⟩]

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

end Quic.StreamFree.ARM64
