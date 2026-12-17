import Proofs.QuicConnFreeRefinement
import Proofs.QuicStreamFreeX86Trace
import Expected.QuicConnFreeX86Complete

namespace Quic.ConnFree.X86_64

open Quic.Baseline Quic.HeapAlloc
open Quic.HeapFree.Registered (Event)
open Quic.ConnFree.Registered
open Quic.StreamFree (Shape shape)

abbrev HeapArgs := Quic.HeapFree.Registered.Buffers

def frameBase (p : Buffers) := p.sp - 120
def inputCell (p : Buffers) := frameBase p + 32
def outputCell (p : Buffers) := frameBase p + 40
def releaseCell (p : Buffers) := frameBase p + 48

def position (p : Buffers) : Phase → Address
  | .enter => p.entry
  | .tls => p.entry + 23
  | .inspect => p.entry + 48
  | .history => p.entry + 83
  | .ring => p.entry + 101
  | .token => p.entry + 122
  | .spaces => p.entry + 147
  | .tx _ => p.entry + 160
  | .rx _ => p.entry + 185
  | .clear _ => p.entry + 210
  | .head => p.entry + 244
  | .loop _ => p.entry + 251
  | .returned => p.ret

def resume : Site → Nat
  | .tls => 48
  | .history => 101
  | .ring => 122
  | .token => 147
  | .tx => 185
  | .rx => 210

def heapArgs (p : Buffers) (site : Site) : HeapArgs :=
  ⟨p.heapEntry, p.state, releaseCell p, p.sp - 128,
    p.entry + BitVec.ofNat 64 (resume site), p.extent⟩

def streamArgs (p : Buffers) : StreamFree.Registered.Buffers :=
  ⟨p.streamEntry, p.heapEntry, p.connEntry, p.indexEntry, p.slotEntry, p.state,
    outputCell p, p.sp - 128, p.entry + 310, p.extent⟩

noncomputable def heapLog (p : HeapArgs) (off : Nat) (sh : Shape) : List Event :=
  if off = 0 then Quic.HeapFree.X86_64.zeroTrace p
  else Quic.StreamFree.X86_64.heapLog p off sh

noncomputable def streamLog (p : Buffers) (l : Layout) (s : Member) (ss : List Member)
    (sh : Shape) : List Event :=
  let key : StreamFree.Registered.Public :=
    ⟨streamArgs p, focus l s ss, s.tx, s.rx, sh.start, sh.top, sh.blocks, sh.lists⟩
  (StreamFree.Registered.operations key).flatMap (Quic.StreamFree.X86_64.trace key)

def stateAt (p : Buffers) (offset : Nat) := p.state + BitVec.ofNat 64 offset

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
   ⟨p.entry + 20, 3, []⟩]

def ringTest (p : Buffers) (l : Layout) : List Event :=
  [⟨p.entry + 48, 7, [(.read, stateAt p l.conn + 2192, 8)]⟩,
   ⟨p.entry + 55, 3, []⟩,
   ⟨p.entry + 58, 2, []⟩]

def historyTest (p : Buffers) (l : Layout) (off : Nat) : List Event :=
  [⟨p.entry + 60, 7, [(.read, stateAt p l.conn + 2200, 8)]⟩,
   ⟨p.entry + 67, 4, []⟩,
   ⟨p.entry + 71, 3, []⟩,
   ⟨p.entry + 74, 4, [(.read, stateAt p off, 8)]⟩,
   ⟨p.entry + 78, 3, []⟩,
   ⟨p.entry + 81, 2, []⟩]

def tlsCall (p : Buffers) (l : Layout) : List Event :=
  [⟨p.entry + 23, 7, [(.read, stateAt p l.conn + 2032, 8)]⟩,
   ⟨p.entry + 30, 5, [(.write, releaseCell p, 8)]⟩,
   ⟨p.entry + 35, 5, []⟩,
   ⟨p.entry + 40, 3, []⟩,
   ⟨p.entry + 43, 5, [(.write, p.sp - 128, 8)]⟩]

def historyCall (p : Buffers) : List Event :=
  [⟨p.entry + 83, 5, [(.write, releaseCell p, 8)]⟩,
   ⟨p.entry + 88, 5, []⟩,
   ⟨p.entry + 93, 3, []⟩,
   ⟨p.entry + 96, 5, [(.write, p.sp - 128, 8)]⟩]

def ringCall (p : Buffers) : List Event :=
  [⟨p.entry + 101, 3, []⟩,
   ⟨p.entry + 104, 5, [(.write, releaseCell p, 8)]⟩,
   ⟨p.entry + 109, 5, []⟩,
   ⟨p.entry + 114, 3, []⟩,
   ⟨p.entry + 117, 5, [(.write, p.sp - 128, 8)]⟩]

def tokenCall (p : Buffers) (l : Layout) : List Event :=
  [⟨p.entry + 122, 7, [(.read, stateAt p l.conn + 328, 8)]⟩,
   ⟨p.entry + 129, 5, [(.write, releaseCell p, 8)]⟩,
   ⟨p.entry + 134, 5, []⟩,
   ⟨p.entry + 139, 3, []⟩,
   ⟨p.entry + 142, 5, [(.write, p.sp - 128, 8)]⟩]

def txCall (p : Buffers) (l : Layout) (i : Nat) : List Event :=
  [⟨p.entry + 160, 7, [(.read, stateAt p (l.space i) + 368, 8)]⟩,
   ⟨p.entry + 167, 5, [(.write, releaseCell p, 8)]⟩,
   ⟨p.entry + 172, 5, []⟩,
   ⟨p.entry + 177, 3, []⟩,
   ⟨p.entry + 180, 5, [(.write, p.sp - 128, 8)]⟩]

def rxCall (p : Buffers) (l : Layout) (i : Nat) : List Event :=
  [⟨p.entry + 185, 7, [(.read, stateAt p (l.space i) + 392, 8)]⟩,
   ⟨p.entry + 192, 5, [(.write, releaseCell p, 8)]⟩,
   ⟨p.entry + 197, 5, []⟩,
   ⟨p.entry + 202, 3, []⟩,
   ⟨p.entry + 205, 5, [(.write, p.sp - 128, 8)]⟩]

def spaceStart (p : Buffers) : List Event :=
  [⟨p.entry + 147, 7, []⟩,
   ⟨p.entry + 154, 6, []⟩]

def spaceEnd (p : Buffers) (l : Layout) (i : Nat) : List Event :=
  [⟨p.entry + 210, 11, [(.write, stateAt p (l.space i) + 368, 8)]⟩,
   ⟨p.entry + 221, 11, [(.write, stateAt p (l.space i) + 392, 8)]⟩,
   ⟨p.entry + 232, 7, []⟩,
   ⟨p.entry + 239, 3, []⟩,
   ⟨p.entry + 242, 2, []⟩]

def readHead (p : Buffers) (l : Layout) : List Event :=
  [⟨p.entry + 244, 7, [(.read, stateAt p l.conn + 2184, 8)]⟩]

def streamTest (p : Buffers) : List Event :=
  [⟨p.entry + 251, 4, []⟩,
   ⟨p.entry + 255, 2, []⟩]

def slotCall (p : Buffers) : List Event :=
  [⟨p.entry + 257, 5, [(.write, inputCell p, 8)]⟩,
   ⟨p.entry + 262, 7, []⟩,
   ⟨p.entry + 269, 5, []⟩,
   ⟨p.entry + 274, 5, []⟩,
   ⟨p.entry + 279, 5, [(.write, p.sp - 128, 8)]⟩]

def streamCall (p : Buffers) (l : Layout) (i : Nat) : List Event :=
  [⟨p.entry + 284, 5, [(.read, outputCell p, 8)]⟩,
   ⟨p.entry + 289, 4, []⟩,
   ⟨p.entry + 293, 4, [(.read, stateAt p (l.base.slot i) + 24, 8)]⟩,
   ⟨p.entry + 297, 5, []⟩,
   ⟨p.entry + 302, 3, []⟩,
   ⟨p.entry + 305, 5, [(.write, p.sp - 128, 8)]⟩]

def again (p : Buffers) : List Event :=
  [⟨p.entry + 310, 2, []⟩]

def epilogue (p : Buffers) (l : Layout) : List Event :=
  [⟨p.entry + 312, 2, []⟩,
   ⟨p.entry + 314, 7, [(.write, stateAt p l.conn + 2032, 8)]⟩,
   ⟨p.entry + 321, 7, [(.write, stateAt p l.conn + 2192, 8)]⟩,
   ⟨p.entry + 328, 7, [(.write, stateAt p l.conn + 328, 8)]⟩,
   ⟨p.entry + 335, 3, [(.write, stateAt p l.conn + 4, 4)]⟩,
   ⟨p.entry + 338, 4, []⟩,
   ⟨p.entry + 342, 2, [(.read, p.sp - 48, 8)]⟩,
   ⟨p.entry + 344, 2, [(.read, p.sp - 40, 8)]⟩,
   ⟨p.entry + 346, 2, [(.read, p.sp - 32, 8)]⟩,
   ⟨p.entry + 348, 2, [(.read, p.sp - 24, 8)]⟩,
   ⟨p.entry + 350, 1, [(.read, p.sp - 16, 8)]⟩,
   ⟨p.entry + 351, 1, [(.read, p.sp - 8, 8)]⟩,
   ⟨p.entry + 352, 1, [(.read, p.sp, 8)]⟩]

def callLog (p : Buffers) (l : Layout) (i : Nat) : Site → List Event
  | .tls => tlsCall p l
  | .history => historyCall p
  | .ring => ringCall p
  | .token => tokenCall p l
  | .tx => txCall p l i
  | .rx => rxCall p l i

noncomputable def trace (key : Public) (action : Action) : List Event :=
  let p := key.buffers
  let l := key.layout
  match action with
  | .enter => openLog p
  | .inspect => ringTest p l ++
      if key.fields.ring = 0 then [] else historyTest p l key.fields.descriptor
  | .call site i off sh => callLog p l i site ++ heapLog (heapArgs p site) off sh
  | .spaces => spaceStart p
  | .clear i => spaceEnd p l i
  | .head => readHead p l
  | .stream s ss sh =>
    streamTest p ++ slotCall p ++ slotLog p ++ streamCall p l s.index ++
      streamLog p l s ss sh ++ again p
  | .exit => streamTest p ++ epilogue p l

end Quic.ConnFree.X86_64
