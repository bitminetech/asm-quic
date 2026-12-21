import Reference.QuicOnAckReceipts
import Proofs.QuicOnAckRanges

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt written wordPreserved subvalid subinside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.Put24.Contract (Profile)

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

variable {p : Profile} {b : Buffers} {m u : Bytes} {v w : Address}
  {d : Nat} {r : Receipt} {rows : List Receipt} {slots : List (Nat × Address)}

theorem Block24.hit (h : Block24 b v) (g : Geometry p b) (fit : d+8 ≤ 24) :
    inside b.state (v + BitVec.ofNat 64 d) 8 :=
  subinside h.span (inside_offset (subvalid g.state h.span) fit (by decide))

theorem Block24.first (h : Block24 b v) (g : Geometry p b) : inside b.state v 8 := by
  simpa using h.hit g (d := 0) (by decide)

theorem Block24.align (h : Block24 b v) (g : Geometry p b) (fit : d+8 ≤ 24) (al : d%8 = 0) :
    (v + BitVec.ofNat 64 d).toNat%8 = 0 := by
  have eq : (v + BitVec.ofNat 64 d).toNat = v.toNat+d :=
    offset_nat (subvalid g.state h.span) fit (by decide)
  have := h.aligned
  omega

theorem Installed.stateWord (h : Installed p b m u slots) (g : Geometry p b)
    (hit : inside b.state v 8) : wordAt u v = wordAt m v :=
  sameWord g.state hit fun _ mem => h.arena g mem

def markRow (m : Bytes) (v : Address) (r : Receipt) := written m (v+16) (r.info ||| 4)

def updateRow (m : Bytes) (v : Address) (r : Receipt) (space : Address) (rs : List Range) :=
  if r.covered space rs then markRow m v r else m

def markRows (space : Address) (rs : List Range) : Bytes → Address → List Receipt → Bytes
  | m, _, [] => m
  | m, v, r::rows => markRows space rs (updateRow m v r space rs) (v+24) rows

theorem Rows.before (g : Geometry p b) (h : Rows b m v rows)
    (away : w.toNat+8 ≤ v.toNat) (data : Address) : Rows b (written m w data) v rows := by
  induction h with
  | nil => exact .nil _
  | @cons v r rs head step _ ih =>
    have h8 : (v+8).toNat = v.toNat+8 := offset_nat (subvalid g.state head.span) (d := 8) (w := 8) (by change _ ≤ 24;decide) (by decide)
    have h16 : (v+16).toNat = v.toNat+16 := offset_nat (subvalid g.state head.span) (d := 16) (w := 8) (by change _ ≤ 24;decide) (by decide)
    refine .cons ⟨head.toBlock24,?_,?_,?_⟩ step ?_
    · rw [wordPreserved _ _ _ _ (.inl away),head.number]
    · rw [wordPreserved _ _ _ _ (.inl (by omega)),head.time]
    · rw [wordPreserved _ _ _ _ (.inl (by omega)),head.info]
    cases rs with
    | nil => exact .nil _
    | cons r rs =>
      apply ih
      rw [step (by simp)]
      omega

theorem Rows.afterRow (g : Geometry p b) (head : RowData b m v r)
    (step : rows ≠ [] → (v+24).toNat = v.toNat+24) (tail : Rows b m (v+24) rows)
    (space : Address) (rs : List Range) :
    Rows b (updateRow m v r space rs) (v+24) rows := by
  unfold updateRow
  split
  · cases rows with
    | nil => exact .nil _
    | cons x xs =>
      apply tail.before g
      have pos : (v+16).toNat = v.toNat+16 := offset_nat (subvalid g.state head.span)
        (d := 16) (w := 8) (by change _ ≤ 24;decide) (by decide)
      rw [step (by simp),pos];omega
  exact tail

end Quic.OnAck.Registered
