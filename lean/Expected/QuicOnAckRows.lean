import Expected.QuicOnAckRanges
import Reference.QuicOnAckReceipts

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt written)
def sent (b : Buffers) (m : Bytes) := wordAt m (b.connection+2192)
def capacity (b : Buffers) (m : Bytes) := wordAt m (b.connection+2200)
def trailer (b : Buffers) (m : Bytes) := b.arena + (sent b m + (capacity b m <<< 7))
def historyBase (b : Buffers) (m : Bytes) := b.arena + wordAt m (trailer b m)
def historyCount (b : Buffers) (m : Bytes) := wordAt m (trailer b m+16)

structure Block24 (b : Buffers) (v : Address) : Prop where
  span : inside b.state v 24
  aligned : v.toNat % 8 = 0

structure RowData (b : Buffers) (m : Bytes) (v : Address) (r : Receipt) : Prop
    extends Block24 b v where
  number : wordAt m v = r.number
  time : wordAt m (v+8) = r.time
  info : wordAt m (v+16) = r.info

inductive Rows (b : Buffers) (m : Bytes) : Address → List Receipt → Prop
  | nil (v) : Rows b m v []
  | cons {v r rs} (head : RowData b m v r) (step : rs ≠ [] → (v+24).toNat = v.toNat+24)
      (tail : Rows b m (v+24) rs) : Rows b m v (r::rs)

structure Table (b : Buffers) (m : Bytes) (rows : List Receipt) : Prop where
  absent : sent b m = 0 → rows = []
  allocated : sent b m ≠ 0 → Block24 b (trailer b m) ∧
    (historyCount b m).toNat = rows.length ∧ Rows b m (historyBase b m) rows

def markRow (m : Bytes) (v : Address) (r : Receipt) := written m (v+16) (r.info ||| 4)

def updateRow (m : Bytes) (v : Address) (r : Receipt) (space : Address) (rs : List Range) :=
  if r.covered space rs then markRow m v r else m

def markRows (space : Address) (rs : List Range) : Bytes → Address → List Receipt → Bytes
  | m, _, [] => m
  | m, v, r::rows => markRows space rs (updateRow m v r space rs) (v+24) rows

end Quic.OnAck.Registered
