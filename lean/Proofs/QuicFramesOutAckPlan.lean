import Proofs.QuicFramesOutWord

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt submem subvalid subinside)
open Quic.StreamOut.Registered (regionByte)
open Quic.StreamRead (snapshot address)
open Quic.AppFrames.Registered (Slot SlotWords Updated)

variable {p : Profile} {b : Buffers} {orig m t u : Bytes} {q : State}
    {slots : List (Nat × Address)} {n : Nat}


inductive AckPlan where
  | send | skip | query
  deriving DecidableEq

def schedule (b : Buffers) : AckPlan :=
  if b.gate.spaceFlags &&& 16 ≠ 0 then .send
  else if b.ackCount = 0 then .skip
  else if b.space ≠ 2 then .send
  else if b.ackAt.toNat ≤ b.now then .send
  else .query

def ackPlan (b : Buffers) := if b.ranges.length = 0 then AckPlan.skip else schedule b

def AckPlan.due (plan : AckPlan) (pending : Bool) :=
  match plan with
  | .send => true
  | .skip => false
  | .query => pending

theorem scheduleDue (b : Buffers) (m : Bytes) :
    (schedule b).due (piggyback (readRequest b m) (initial b (byteView m))) =
      ackDue (readRequest b m) (initial b (byteView m)) := by
  let pending := piggyback (readRequest b m) (initial b (byteView m))
  change (schedule b).due pending = ((b.gate.spaceFlags &&& 16) != 0 ||
    (b.ackCount != 0 && (b.space != 2 || decide (b.ackAt.toNat ≤ b.now) || pending)))
  unfold schedule
  repeat' split
  all_goals simp_all [AckPlan.due]
  rename_i _ nonzero _ later
  rw [show (b.ackCount != 0) = true by simpa using nonzero,decide_eq_false (Nat.not_le.mpr later)]
  simp

theorem Geometry.clockRead (g : Geometry p b) : inside b.state (b.arena+208) 8 := by
  have := g.tableEnd
  have := g.connStart
  have := g.conn
  exact inside_offset g.state (d := 208) (by change _ ≤ b.q.arena;omega) (by decide)

theorem Geometry.clockAligned (g : Geometry p b) : (b.arena+208).toNat%8 = 0 := by
  have hit := g.clockRead
  have := g.tableEnd
  have := g.connStart
  have := g.conn
  have pos : (b.arena+208).toNat = b.arena.toNat+208 :=
    offset_nat g.state (d := 208) (w := 8) (by change _ ≤ b.q.arena;omega) (by decide)
  rw [pos,Nat.add_mod,g.aligned _ (by simp)]

structure AckFields (b : Buffers) (w : Word) : Prop where
  count : w (b.sprec+40) = b.ackCount.toBitVec
  flags : w b.sprec = b.gate.spaceFlags.toBitVec
  deadline : w (b.sprec+48) = b.ackAt.toBitVec
  now : w (b.arena+208) = BitVec.ofNat 64 b.now

theorem Installed.ackFields (bank : Installed p b m t slots) (g : Geometry p b)
    {w v : Word} (fields : Inputs b w) (old : Views w m) (cur : Views v t) :
    AckFields b v := by
  have same (x : Address) (hit : inside b.state x 8) : v x = w x := by
    have ok := subvalid g.state hit
    exact (cur _ ok).trans ((bank.arenaWord g hit).trans (old _ ok).symm)
  refine ⟨(same _ (g.spaceRead (i := 40) (by decide))).trans fields.ackCount,
    (same _ (by simpa using g.spaceRead (i := 0) (by decide))).trans fields.keys,
    (same _ (g.spaceRead (i := 48) (by decide))).trans fields.ackAt,?_⟩
  rw [same _ g.clockRead,← fields.clock,BitVec.ofNat_toNat,BitVec.setWidth_eq]

end Quic.FramesOut.Registered
