import Proofs.QuicConnFreeRefinement
import Proofs.QuicStreamFreeARM64Trace
import Expected.QuicConnFreeARM64Complete

namespace Quic.ConnFree.ARM64

open Quic.Baseline Quic.HeapAlloc
open Quic.HeapFree.Registered (Event)
open Quic.ConnFree.Registered
open Quic.StreamFree (Shape shape)

abbrev HeapArgs := Quic.HeapFree.Registered.Buffers

def frameBase (p : Buffers) := p.sp - 128
def inputCell (p : Buffers) := frameBase p + 96
def outputCell (p : Buffers) := frameBase p + 104
def releaseCell (p : Buffers) := frameBase p + 112

def position (p : Buffers) : Phase → Address
  | .enter => p.entry
  | .tls => p.entry + 40
  | .inspect => p.entry + 60
  | .history => p.entry + 88
  | .ring => p.entry + 104
  | .token => p.entry + 124
  | .spaces => p.entry + 144
  | .tx _ => p.entry + 152
  | .rx _ => p.entry + 172
  | .clear _ => p.entry + 192
  | .head => p.entry + 212
  | .loop _ => p.entry + 216
  | .returned => p.ret

def resume : Site → Nat
  | .tls => 60
  | .history => 104
  | .ring => 124
  | .token => 144
  | .tx => 172
  | .rx => 192

def heapArgs (p : Buffers) (site : Site) : HeapArgs :=
  ⟨p.heapEntry, p.state, releaseCell p, p.sp - 128,
    p.entry + BitVec.ofNat 64 (resume site), p.extent⟩

def streamArgs (p : Buffers) : StreamFree.Registered.Buffers :=
  ⟨p.streamEntry, p.heapEntry, p.connEntry, p.indexEntry, p.slotEntry, p.state,
    outputCell p, p.sp - 128, p.entry + 268, p.extent⟩

noncomputable def heapLog (p : HeapArgs) (off : Nat) (sh : Shape) : List Event :=
  if off = 0 then Quic.HeapFree.ARM64.zeroTrace p
  else Quic.StreamFree.ARM64.heapLog p off sh

noncomputable def streamLog (p : Buffers) (l : Layout) (s : Member) (ss : List Member)
    (sh : Shape) : List Event :=
  let key : StreamFree.Registered.Public :=
    ⟨streamArgs p, focus l s ss, s.tx, s.rx, sh.start, sh.top, sh.blocks, sh.lists⟩
  (StreamFree.Registered.operations key).flatMap (Quic.StreamFree.ARM64.trace key)

def stateAt (p : Buffers) (offset : Nat) := p.state + BitVec.ofNat 64 offset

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
   ⟨p.entry + 36, 4, []⟩]

def ringTest (p : Buffers) (l : Layout) : List Event :=
  [⟨p.entry + 60, 4, [(.read, stateAt p l.conn + 2192, 8)]⟩,
   ⟨p.entry + 64, 4, []⟩]

def historyTest (p : Buffers) (l : Layout) (off : Nat) : List Event :=
  [⟨p.entry + 68, 4, [(.read, stateAt p l.conn + 2200, 8)]⟩,
   ⟨p.entry + 72, 4, []⟩,
   ⟨p.entry + 76, 4, []⟩,
   ⟨p.entry + 80, 4, [(.read, stateAt p off, 8)]⟩,
   ⟨p.entry + 84, 4, []⟩]

def tlsCall (p : Buffers) (l : Layout) : List Event :=
  [⟨p.entry + 40, 4, [(.read, stateAt p l.conn + 2032, 8)]⟩,
   ⟨p.entry + 44, 4, [(.write, releaseCell p, 8)]⟩,
   ⟨p.entry + 48, 4, []⟩,
   ⟨p.entry + 52, 4, []⟩,
   ⟨p.entry + 56, 4, []⟩]

def historyCall (p : Buffers) : List Event :=
  [⟨p.entry + 88, 4, [(.write, releaseCell p, 8)]⟩,
   ⟨p.entry + 92, 4, []⟩,
   ⟨p.entry + 96, 4, []⟩,
   ⟨p.entry + 100, 4, []⟩]

def ringCall (p : Buffers) : List Event :=
  [⟨p.entry + 104, 4, []⟩,
   ⟨p.entry + 108, 4, [(.write, releaseCell p, 8)]⟩,
   ⟨p.entry + 112, 4, []⟩,
   ⟨p.entry + 116, 4, []⟩,
   ⟨p.entry + 120, 4, []⟩]

def tokenCall (p : Buffers) (l : Layout) : List Event :=
  [⟨p.entry + 124, 4, [(.read, stateAt p l.conn + 328, 8)]⟩,
   ⟨p.entry + 128, 4, [(.write, releaseCell p, 8)]⟩,
   ⟨p.entry + 132, 4, []⟩,
   ⟨p.entry + 136, 4, []⟩,
   ⟨p.entry + 140, 4, []⟩]

def txCall (p : Buffers) (l : Layout) (i : Nat) : List Event :=
  [⟨p.entry + 152, 4, [(.read, stateAt p (l.space i) + 368, 8)]⟩,
   ⟨p.entry + 156, 4, [(.write, releaseCell p, 8)]⟩,
   ⟨p.entry + 160, 4, []⟩,
   ⟨p.entry + 164, 4, []⟩,
   ⟨p.entry + 168, 4, []⟩]

def rxCall (p : Buffers) (l : Layout) (i : Nat) : List Event :=
  [⟨p.entry + 172, 4, [(.read, stateAt p (l.space i) + 392, 8)]⟩,
   ⟨p.entry + 176, 4, [(.write, releaseCell p, 8)]⟩,
   ⟨p.entry + 180, 4, []⟩,
   ⟨p.entry + 184, 4, []⟩,
   ⟨p.entry + 188, 4, []⟩]

def spaceStart (p : Buffers) : List Event :=
  [⟨p.entry + 144, 4, []⟩,
   ⟨p.entry + 148, 4, []⟩]

def spaceEnd (p : Buffers) (l : Layout) (i : Nat) : List Event :=
  [⟨p.entry + 192, 4, [(.write, stateAt p (l.space i) + 368, 8)]⟩,
   ⟨p.entry + 196, 4, [(.write, stateAt p (l.space i) + 392, 8)]⟩,
   ⟨p.entry + 200, 4, []⟩,
   ⟨p.entry + 204, 4, []⟩,
   ⟨p.entry + 208, 4, []⟩]

def readHead (p : Buffers) (l : Layout) : List Event :=
  [⟨p.entry + 212, 4, [(.read, stateAt p l.conn + 2184, 8)]⟩]

def streamTest (p : Buffers) : List Event :=
  [⟨p.entry + 216, 4, []⟩,
   ⟨p.entry + 220, 4, []⟩]

def slotCall (p : Buffers) : List Event :=
  [⟨p.entry + 224, 4, [(.write, inputCell p, 8)]⟩,
   ⟨p.entry + 228, 4, []⟩,
   ⟨p.entry + 232, 4, []⟩,
   ⟨p.entry + 236, 4, []⟩,
   ⟨p.entry + 240, 4, []⟩]

def streamCall (p : Buffers) (l : Layout) (i : Nat) : List Event :=
  [⟨p.entry + 244, 4, [(.read, outputCell p, 8)]⟩,
   ⟨p.entry + 248, 4, []⟩,
   ⟨p.entry + 252, 4, [(.read, stateAt p (l.base.slot i) + 24, 8)]⟩,
   ⟨p.entry + 256, 4, []⟩,
   ⟨p.entry + 260, 4, []⟩,
   ⟨p.entry + 264, 4, []⟩]

def again (p : Buffers) : List Event :=
  [⟨p.entry + 268, 4, []⟩]

def epilogue (p : Buffers) (l : Layout) : List Event :=
  [⟨p.entry + 272, 4, [(.write, stateAt p l.conn + 2032, 8)]⟩,
   ⟨p.entry + 276, 4, [(.write, stateAt p l.conn + 2192, 8)]⟩,
   ⟨p.entry + 280, 4, [(.write, stateAt p l.conn + 328, 8)]⟩,
   ⟨p.entry + 284, 4, [(.write, stateAt p l.conn + 4, 4)]⟩,
   ⟨p.entry + 288, 4, []⟩,
   ⟨p.entry + 292, 4, [(.read, frameBase p + 80, 16)]⟩,
   ⟨p.entry + 296, 4, [(.read, frameBase p + 64, 16)]⟩,
   ⟨p.entry + 300, 4, [(.read, frameBase p + 48, 16)]⟩,
   ⟨p.entry + 304, 4, [(.read, frameBase p + 32, 16)]⟩,
   ⟨p.entry + 308, 4, [(.read, frameBase p + 16, 16)]⟩,
   ⟨p.entry + 312, 4, [(.read, frameBase p + 0, 16)]⟩,
   ⟨p.entry + 316, 4, []⟩]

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

end Quic.ConnFree.ARM64
