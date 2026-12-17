import Proofs.QuicConnFreeRefinement
import Proofs.QuicStreamFreeRISCV64Trace
import Expected.QuicConnFreeRISCV64Complete

namespace Quic.ConnFree.RISCV64

open Quic.Baseline Quic.HeapAlloc
open Quic.HeapFree.Registered (Event)
open Quic.ConnFree.Registered
open Quic.StreamFree (Shape shape)

abbrev HeapArgs := Quic.HeapFree.Registered.Buffers

def frameBase (p : Buffers) := p.sp - 144
def inputCell (p : Buffers) := frameBase p + 112
def outputCell (p : Buffers) := frameBase p + 120
def releaseCell (p : Buffers) := frameBase p + 128

def position (p : Buffers) : Phase → Address
  | .enter => p.entry
  | .tls => p.entry + 34
  | .inspect => p.entry + 48
  | .history => p.entry + 82
  | .ring => p.entry + 92
  | .token => p.entry + 104
  | .spaces => p.entry + 118
  | .tx _ => p.entry + 124
  | .rx _ => p.entry + 138
  | .clear _ => p.entry + 152
  | .head => p.entry + 170
  | .loop _ => p.entry + 178
  | .returned => p.ret

def resume : Site → Nat
  | .tls => 48
  | .history => 92
  | .ring => 104
  | .token => 118
  | .tx => 138
  | .rx => 152

def heapArgs (p : Buffers) (site : Site) : HeapArgs :=
  ⟨p.heapEntry, p.state, releaseCell p, p.sp - 144,
    p.entry + BitVec.ofNat 64 (resume site), p.extent⟩

def streamArgs (p : Buffers) : StreamFree.Registered.Buffers :=
  ⟨p.streamEntry, p.heapEntry, p.connEntry, p.indexEntry, p.slotEntry, p.state,
    outputCell p, p.sp - 144, p.entry + 214, p.extent⟩

noncomputable def heapLog (p : HeapArgs) (off : Nat) (sh : Shape) : List Event :=
  if off = 0 then Quic.HeapFree.RISCV64.zeroTrace p
  else Quic.StreamFree.RISCV64.heapLog p off sh

noncomputable def streamLog (p : Buffers) (l : Layout) (s : Member) (ss : List Member)
    (sh : Shape) : List Event :=
  let key : StreamFree.Registered.Public :=
    ⟨streamArgs p, focus l s ss, s.tx, s.rx, sh.start, sh.top, sh.blocks, sh.lists⟩
  (StreamFree.Registered.operations key).flatMap (Quic.StreamFree.RISCV64.trace key)

def stateAt (p : Buffers) (offset : Nat) := p.state + BitVec.ofNat 64 offset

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
   ⟨p.entry + 32, 4, []⟩]

def ringTest (p : Buffers) (l : Layout) : List Event :=
  [⟨p.entry + 48, 4, []⟩,
   ⟨p.entry + 52, 4, [(.read, stateAt p l.conn + 2192, 8)]⟩,
   ⟨p.entry + 56, 4, []⟩]

def historyTest (p : Buffers) (l : Layout) (off : Nat) : List Event :=
  [⟨p.entry + 60, 4, []⟩,
   ⟨p.entry + 64, 4, [(.read, stateAt p l.conn + 2200, 8)]⟩,
   ⟨p.entry + 68, 4, []⟩,
   ⟨p.entry + 70, 4, []⟩,
   ⟨p.entry + 74, 2, []⟩,
   ⟨p.entry + 76, 4, [(.read, stateAt p off, 8)]⟩,
   ⟨p.entry + 80, 4, []⟩]

def tlsCall (p : Buffers) (l : Layout) : List Event :=
  [⟨p.entry + 34, 4, [(.read, stateAt p l.conn + 2032, 8)]⟩,
   ⟨p.entry + 38, 2, [(.write, releaseCell p, 8)]⟩,
   ⟨p.entry + 40, 4, []⟩,
   ⟨p.entry + 42, 2, []⟩,
   ⟨p.entry + 44, 4, []⟩]

def historyCall (p : Buffers) : List Event :=
  [⟨p.entry + 82, 2, [(.write, releaseCell p, 8)]⟩,
   ⟨p.entry + 84, 4, []⟩,
   ⟨p.entry + 86, 2, []⟩,
   ⟨p.entry + 88, 4, []⟩]

def ringCall (p : Buffers) : List Event :=
  [⟨p.entry + 92, 4, []⟩,
   ⟨p.entry + 94, 2, [(.write, releaseCell p, 8)]⟩,
   ⟨p.entry + 96, 4, []⟩,
   ⟨p.entry + 98, 2, []⟩,
   ⟨p.entry + 100, 4, []⟩]

def tokenCall (p : Buffers) (l : Layout) : List Event :=
  [⟨p.entry + 104, 4, [(.read, stateAt p l.conn + 328, 8)]⟩,
   ⟨p.entry + 108, 4, [(.write, releaseCell p, 8)]⟩,
   ⟨p.entry + 110, 2, []⟩,
   ⟨p.entry + 112, 4, []⟩,
   ⟨p.entry + 114, 4, []⟩]

def txCall (p : Buffers) (l : Layout) (i : Nat) : List Event :=
  [⟨p.entry + 124, 4, [(.read, stateAt p (l.space i) + 368, 8)]⟩,
   ⟨p.entry + 128, 4, [(.write, releaseCell p, 8)]⟩,
   ⟨p.entry + 130, 2, []⟩,
   ⟨p.entry + 132, 4, []⟩,
   ⟨p.entry + 134, 4, []⟩]

def rxCall (p : Buffers) (l : Layout) (i : Nat) : List Event :=
  [⟨p.entry + 138, 4, [(.read, stateAt p (l.space i) + 392, 8)]⟩,
   ⟨p.entry + 142, 2, [(.write, releaseCell p, 8)]⟩,
   ⟨p.entry + 144, 4, []⟩,
   ⟨p.entry + 146, 2, []⟩,
   ⟨p.entry + 148, 4, []⟩]

def spaceStart (p : Buffers) : List Event :=
  [⟨p.entry + 118, 4, []⟩,
   ⟨p.entry + 122, 2, []⟩]

def spaceEnd (p : Buffers) (l : Layout) (i : Nat) : List Event :=
  [⟨p.entry + 152, 4, [(.write, stateAt p (l.space i) + 368, 8)]⟩,
   ⟨p.entry + 156, 4, [(.write, stateAt p (l.space i) + 392, 8)]⟩,
   ⟨p.entry + 160, 4, []⟩,
   ⟨p.entry + 164, 4, []⟩,
   ⟨p.entry + 166, 4, []⟩]

def readHead (p : Buffers) (l : Layout) : List Event :=
  [⟨p.entry + 170, 4, []⟩,
   ⟨p.entry + 174, 4, [(.read, stateAt p l.conn + 2184, 8)]⟩]

def streamTest (p : Buffers) : List Event :=
  [⟨p.entry + 178, 2, []⟩,
   ⟨p.entry + 180, 4, []⟩]

def slotCall (p : Buffers) : List Event :=
  [⟨p.entry + 184, 4, [(.write, inputCell p, 8)]⟩,
   ⟨p.entry + 186, 4, []⟩,
   ⟨p.entry + 190, 2, []⟩,
   ⟨p.entry + 192, 4, []⟩,
   ⟨p.entry + 194, 4, []⟩]

def streamCall (p : Buffers) (l : Layout) (i : Nat) : List Event :=
  [⟨p.entry + 198, 2, [(.read, outputCell p, 8)]⟩,
   ⟨p.entry + 200, 4, []⟩,
   ⟨p.entry + 202, 4, [(.read, stateAt p (l.base.slot i) + 24, 8)]⟩,
   ⟨p.entry + 206, 2, []⟩,
   ⟨p.entry + 208, 4, []⟩,
   ⟨p.entry + 210, 4, []⟩]

def again (p : Buffers) : List Event :=
  [⟨p.entry + 214, 2, []⟩]

def epilogue (p : Buffers) (l : Layout) : List Event :=
  [⟨p.entry + 216, 4, [(.write, stateAt p l.conn + 2032, 8)]⟩,
   ⟨p.entry + 220, 4, []⟩,
   ⟨p.entry + 224, 4, [(.write, stateAt p l.conn + 2192, 8)]⟩,
   ⟨p.entry + 228, 4, [(.write, stateAt p l.conn + 328, 8)]⟩,
   ⟨p.entry + 232, 4, [(.write, stateAt p l.conn + 4, 4)]⟩,
   ⟨p.entry + 236, 4, []⟩,
   ⟨p.entry + 238, 2, [(.read, frameBase p + 0, 8)]⟩,
   ⟨p.entry + 240, 4, [(.read, frameBase p + 8, 8)]⟩,
   ⟨p.entry + 242, 2, [(.read, frameBase p + 16, 8)]⟩,
   ⟨p.entry + 244, 4, [(.read, frameBase p + 24, 8)]⟩,
   ⟨p.entry + 246, 2, [(.read, frameBase p + 32, 8)]⟩,
   ⟨p.entry + 248, 4, [(.read, frameBase p + 40, 8)]⟩,
   ⟨p.entry + 250, 2, [(.read, frameBase p + 48, 8)]⟩,
   ⟨p.entry + 252, 4, [(.read, frameBase p + 56, 8)]⟩,
   ⟨p.entry + 254, 2, [(.read, frameBase p + 64, 8)]⟩,
   ⟨p.entry + 256, 4, [(.read, frameBase p + 72, 8)]⟩,
   ⟨p.entry + 258, 2, [(.read, frameBase p + 80, 8)]⟩,
   ⟨p.entry + 260, 4, [(.read, frameBase p + 88, 8)]⟩,
   ⟨p.entry + 262, 2, [(.read, frameBase p + 96, 8)]⟩,
   ⟨p.entry + 264, 4, []⟩,
   ⟨p.entry + 266, 2, []⟩]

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

end Quic.ConnFree.RISCV64
