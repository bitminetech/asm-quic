import Proofs.QuicFrameCloseStoreFrame
import Proofs.QuicFrameCloseMark
import Proofs.QuicFrameCloseReference

namespace Quic.FrameClose.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt written wordPreserved submem subvalid)
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (offset_nat offset_in)

variable {p : Profile} {b : Buffers} {m orig : Bytes} {code : Address}

theorem clockWord (g : Geometry p b)
    (safe : ∀ v, untouched p b v → m v.toNat = orig v.toNat) :
    wordAt m b.now = word orig b.now := by
  unfold wordAt word
  apply congrArg (BitVec.ofNat 64)
  apply StreamDropRx.readLE_agree
  intro i hi
  have hit := offset_in g.clockValid (coversBase b.now 8) hi
  have pos := offset_nat g.clockValid (d := i) (w := 1) hi (by decide)
  have keep := safe _ ⟨g.inputs _ (by simp) b.arena (by simp) _ hit,
    fun h => g.inputs _ (by simp) (b.stack p) (by simp) _ hit
      (submem (Geometry.scratchStack p b) h)⟩
  exact pos ▸ keep

theorem snapshotField (g : Geometry p b) (h : View b m (marked b orig)) (d : Nat)
    (bound : d + 8 ≤ 2520) (away : d + 8 ≤ 88 ∨ 96 ≤ d) :
    wordAt m (b.state + BitVec.ofNat 64 d) = word orig (b.state + BitVec.ofNat 64 d) := by
  let v := b.state + BitVec.ofNat 64 d
  have hit := g.stateField bound
  have eq : wordAt m v = wordAt (marked b orig) v := by
    unfold wordAt
    apply congrArg (BitVec.ofNat 64)
    apply StreamDropRx.readLE_agree
    intro i hi
    have x := h _ (.inr (offset_in g.state hit hi))
    have pos := offset_nat (subvalid g.state hit) (d := i) (w := 1) hi (by decide)
    exact pos ▸ x
  refine eq.trans (wordPreserved orig (b.state+88) 2 v ?_)
  have x := offset_nat g.state (d := d) (w := 8) bound (by decide)
  have y := offset_nat g.state (d := 88) (w := 8) (by change 88+8 ≤ 2520; decide) (by decide)
  change v.toNat = b.state.toNat + d at x
  change (b.state + 88).toNat = b.state.toNat + 88 at y
  omega

def transition (b : Buffers) (orig : Bytes) (code : Address) :=
  let s := snapshot b orig
  (ConnDrain.reference s.state s.flags code s.now s.smooth s.variance s.maxDelay).2

def drainWrites (b : Buffers) (orig : Bytes) (code : Address) :=
  ConnDrain.connectionWrites b.state (transition b orig code)

theorem applyAccepted (b : Buffers) (orig : Bytes) (d : Option ConnDrain.Transition) :
    applyWords orig (writes b (some ⟨2,d⟩)) =
      applyWords (marked b orig) (ConnDrain.connectionWrites b.state d) := rfl

theorem afterAccepted (ok : peerCode b.app (packetBytes b orig) = some code) :
    after b orig = applyWords (marked b orig) (drainWrites b orig code) := by
  unfold after outcome
  rw [accepts _ ok]
  exact applyAccepted b orig (transition b orig code)

theorem afterRefused (bad : peerCode b.app (packetBytes b orig) = none) :
    after b orig = orig := by
  unfold after outcome
  rw [rejects _ bad]
  rfl

structure DrainInputs (p : Profile) (b : Buffers) (orig : Bytes) (code : Address)
    (read : Address → Address) : Prop where
  state : read (b.state + 8) = (snapshot b orig).state
  flags : read (b.state + 72) = (snapshot b orig).flags
  error : read (b.peer p) = code
  now : read b.now = (snapshot b orig).now
  smooth : read (b.state + 2272) = (snapshot b orig).smooth
  variance : read (b.state + 2280) = (snapshot b orig).variance
  delay : read (b.state + 2096) = (snapshot b orig).maxDelay

theorem inputsOfView (g : Geometry p b) (h : View b m (marked b orig))
    (safe : ∀ v, untouched p b v → m v.toNat = orig v.toNat)
    (value : wordAt m (b.peer p) = code)
    {read : Address → Address} (bytes : ∀ v : Address, v.toNat + 8 ≤ 2^64 → read v = wordAt m v) :
    DrainInputs p b orig code read := by
  have field := fun d hd ha => (bytes _ (subvalid g.state (g.stateField (d := d) hd))).trans
    (snapshotField g h d hd ha)
  exact ⟨field 8 (by decide) (by decide),field 72 (by decide) (by decide),
    (bytes _ (peerCell g).fit).trans value,(bytes _ g.clockValid).trans (clockWord g safe),
    field 2272 (by decide) (by decide),field 2280 (by decide) (by decide),field 2096 (by decide) (by decide)⟩

theorem DrainInputs.result {read : Address → Address} (h : DrainInputs p b orig code read) :
    (ConnDrain.outcome read b.state (b.peer p) b.now).2 = drainWrites b orig code := by
  change ConnDrain.connectionWrites b.state (ConnDrain.reference (read (b.state + 8))
    (read (b.state + 72)) (read (b.peer p)) (read b.now) (read (b.state + 2272))
    (read (b.state + 2280)) (read (b.state + 2096))).2 = _
  rw [h.state,h.flags,h.error,h.now,h.smooth,h.variance,h.delay]
  rfl

theorem inactive {life : Address} (eq : life = (snapshot b orig).state) (high : 4 ≤ life.toNat)
    (code : Address) : drainWrites b orig code = [] := by
  rw [eq] at high
  unfold drainWrites transition
  simp only [ConnDrain.reference,if_pos high]
  rfl

end Quic.FrameClose.Registered
