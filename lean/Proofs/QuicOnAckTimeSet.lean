import Proofs.QuicOnAckRound
import Proofs.QuicOnAckDecision

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.StreamFree.Registered (wordAt)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Profile)

def hasStamp (z : Evidence) := z.flags.getLsbD 2 = true → ∃ w, z.stamp = some w

theorem stampSet {z : Evidence} (ok : hasStamp z) (eligible : z.flags &&& 6 = 6) :
    ∃ w, z.stamp = some w := by
  apply ok
  have h := congrArg (fun v : Address => v.getLsbD 2) eligible
  simpa only [BitVec.getLsbD_and,show (6 : Address).getLsbD 2 = true by decide,Bool.and_true] using h

theorem hasStamp.add {z : Evidence} (ok : hasStamp z) (i : Address)
    (low : i.getLsbD 2 = false) : hasStamp (z.add i) := by
  simpa only [hasStamp,Evidence.add,BitVec.getLsbD_or,low,Bool.or_false] using ok

theorem hasStamp.record (z : Evidence) (w : Address) : hasStamp (z.remember w) :=
  fun _ => ⟨w,rfl⟩

theorem hasStamp.hist {z : Evidence} (ok : hasStamp z) (space top : Word) (rs : List Range)
    (rows : List Receipt) : hasStamp (scanReceipts space top rs rows z) := by
  induction rows generalizing z with
  | nil => exact ok
  | cons row tail ih =>
    apply ih (z := row.apply space top rs z)
    unfold Receipt.apply Receipt.report
    split
    · split
      · split
        · exact hasStamp.record _ _
        · exact ok.add _ (by decide)
      · exact ok
    · exact ok

theorem hasStamp.sent {z : Evidence} (ok : hasStamp z) (q : Request) (rs : List Range)
    (top : Address) (rows : List Receipt) : hasStamp (rows.foldl (reportSent q rs top) z) := by
  induction rows generalizing z with
  | nil => exact ok
  | cons row tail ih =>
    apply ih (z := reportSent q rs top z row)
    unfold reportSent Receipt.acknowledged
    split
    · split
      · exact hasStamp.record _ _
      · unfold Receipt.noticed
        split
        · exact ok.add _ (by decide)
        · exact (ok.add 1 (by decide)).add _ (by decide)
    · exact ok

theorem scanStamp (d : Decision) (q : Request) (rs : List Range) (top : Address)
    (hist rows : List Receipt) :
    hasStamp (rows.foldl (reportSent q rs top) (scanReceipts q.space top rs hist ⟨d.flags,none⟩)) := by
  apply hasStamp.sent
  apply hasStamp.hist
  cases d <;> intro h <;> contradiction

def receivedAt (b : Buffers) (u : Bytes) := wordAt u b.clock

variable {b : Buffers} {p : Profile}

theorem Geometry.clockAccess (g : Geometry p b) : inside b.state b.clock 8 := by
  have loc : b.clock.toNat = b.arena.toNat + 208 :=
    Quic.HeapAlloc.Registered.offset_nat g.state (d := 208) (w := 8) (by have := g.conn;exact show 208+8 ≤ b.extent by omega) (by decide)
  have := g.conn
  unfold inside
  change b.arena.toNat ≤ b.clock.toNat ∧ b.clock.toNat + 8 ≤ b.arena.toNat + b.extent
  omega

theorem Geometry.clockAligned (g : Geometry p b) : b.clock.toNat % 8 = 0 := by
  have loc : b.clock.toNat = b.arena.toNat + 208 :=
    Quic.HeapAlloc.Registered.offset_nat g.state (d := 208) (w := 8) (by have := g.conn;exact show 208+8 ≤ b.extent by omega) (by decide)
  have := g.aligned b.arena (by simp)
  omega

end Quic.OnAck.Registered
