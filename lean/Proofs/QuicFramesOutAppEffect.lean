import Proofs.QuicFramesOutAppWire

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

variable {r : Address} {targets : ApplicationTargets}


set_option maxHeartbeats 2000000
set_option maxRecDepth 30000

def afterApp (b : Buffers) (orig : Bytes) (q : State) :=
  let a := appResult b orig q
  {q with app := {a with wire := q.app.wire ++ a.wire}}

theorem applicationEq (b : Buffers) (orig : Bytes) (q : State) :
    application (readRequest b orig) q =
      if b.space = 2 ∧ b.phase = 2 then afterApp b orig q else q := by
  unfold application
  simp only [show (readRequest b orig).space = b.space from rfl,
    show (readRequest b orig).phase = b.phase from rfl]
  rfl

theorem AppReply.data (h : AppReply p b q r targets orig t u) (g : Geometry p b)
    (bank : Installed p b m t slots) (dv : DataView p b orig m q)
    (unseen : ∀ i, q.app.changed i = none) (go : b.space = 2 ∧ b.phase = 2) :
    DataView p b orig u (afterApp b orig q) := by
  have wh := dv.within.application
  rw [applicationEq,if_pos go] at wh
  have space (i : Nat) (fit : i+8 ≤ 496) := dv.appSpaceWord g bank h.keep fit
  have keys : wordAt u b.sprec = wordAt m b.sprec := by simpa using space 0 (by decide)
  have flags := h.retained.flags
  have used := h.retained.used
  have same := h.retained.space
  rw [h.result.gate] at flags used same
  refine ⟨wh,?_,?_,(space 40 (by decide)).trans dv.ackCount,
    (space 48 (by decide)).trans dv.ackAt,(space 384 (by decide)).trans dv.cryptoSent,
    h.delivered.flags.trans (congrArg UInt64.toBitVec h.result.flags),?_,
    h.delivered.charged.trans h.result.conn,?_,?_,flags,used,h.wire g bank dv,h.leading g bank dv,
    dv.appUnvisited g bank h.keep unseen⟩
  · intro v safe
    exact (h.keep v (g.appClean dv.room safe)).trans
      ((bank.outside _ safe.2.2.2.2).trans (dv.keep v safe))
  · exact keys.trans (dv.spaceFlags.trans (congrArg UInt64.toBitVec same.symm))
  · refine h.delivered.retire.trans ?_
    change (AppFrames.State.retirement _ _).toBitVec = ((appResult b orig q).retirement b.q).toBitVec
    unfold AppFrames.State.retirement
    rw [h.result.pending]
    rfl
  · intro i delta eq
    change (appResult b orig q).changed i = some delta at eq
    rw [← h.result.changed] at eq
    exact ⟨h.retained.changed i delta eq,h.delivered.streams i delta eq⟩
  · intro i hi
    exact (h.delivered.packet i hi).trans (h.result.packet i hi)

theorem AppReply.fixed (h : AppReply p b q r targets orig t u) (g : Geometry p b)
    (dv : DataView p b orig u (afterApp b orig q)) {word : Word}
    (fields : Inputs b word) (view : Views word orig) :
    FixedGate b (afterApp b orig q).app.gate := by
  have eq (i : Nat) (lo : 2128 ≤ i) (hi : i+8 ≤ 2520) :
      wordAt u (b.connection+BitVec.ofNat 64 i) = word (b.connection+BitVec.ofNat 64 i) := by
    apply dv.fixed g view hi
    intro x
    have := g.space
    cases x <;> simp only [Field.index] <;> omega
  change FixedGate b (appResult b orig q).gate
  rw [← h.result.gate]
  exact ⟨UInt64.toBitVec_inj.mp (h.retained.count.symm.trans
      ((eq 2216 (by decide) (by decide)).trans fields.count)),
    UInt64.toBitVec_inj.mp (h.retained.capacity.symm.trans
      ((eq 2200 (by decide) (by decide)).trans fields.capacity)),
    UInt64.toBitVec_inj.mp (h.retained.flight.symm.trans
      ((eq 2224 (by decide) (by decide)).trans fields.flight)),
    UInt64.toBitVec_inj.mp (h.retained.window.symm.trans
      ((eq 2232 (by decide) (by decide)).trans fields.window))⟩

end Quic.FramesOut.Registered
