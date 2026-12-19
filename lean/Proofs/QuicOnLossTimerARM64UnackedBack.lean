import Proofs.QuicOnLossTimerARM64UnackedEvidence
import Proofs.QuicOnLossTimerARM64PostRoute
import Proofs.QuicOnLossTimerPost
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}

variable {r : SentRing}

structure UnackedSaved (a : Invocation os) (q : Space) (s : State) : Prop where
  bank : Saved a (bytes s.mem)
  state : reg s 24 = a.b.state
  conn : reg s 19 = a.b.connection
  vector : s.vregs = a.initial.vregs
  thread : s.tpidrEl0 = a.initial.tpidrEl0
  fpsr : s.fpsr = a.initial.fpsr
  reserved : s.regs.read 18 = a.initial.regs.read 18 ∧ reg s 31 = reg a.initial 31
  x25 : reg s 25 = reg a.initial 25
  x26 : reg s 26 = reg a.initial 26
  x27 : reg s 27 = reg a.initial 27
  x28 : reg s 28 = reg a.initial 28


  index : reg s 22 = q.id
  saved : reg s 23 = spaceBase a.b.connection q


structure UnackedBack (a : Invocation os) (q : Space) (r : SentRing) (t : State) : Prop where
  pending : Pending a q 460 (posted a.b (original a) q) t
  result : wordAt (bytes t.mem) (a.b.pnInput os.profile) = (probeFields a.b (original a) q r).sent.toBitVec

theorem UnackedEvidence.back (ev : UnackedEvidence a q r s t) (e : Loaded load a)
    (h : UnackedStart a q s) (c : UnackedSaved a q s) : UnackedBack a q r t := by
  have g := e.geometry
  let w := (probeFields a.b (original a) q r).sent.toBitVec

  obtain ⟨f,eq⟩ := store_at e h.framed (.inr g.pnInput.write) ev.mem
  have bank := c.bank.store e (localInput e) w
  have view := h.view.stack g g.pnInput.read w
  change bytes t.mem = written (bytes s.mem) (a.b.pnInput os.profile) w at eq
  rw [← eq] at bank view
  obtain ⟨keeps,ambient⟩ := ev.keep
  refine ⟨⟨⟨⟨⟨ev.pc.trans (by cases os <;> rfl),ev.live,f⟩,?_,bank,?_,?_,?_,?_,?_,?_,?_,?_⟩,
    view,?_,?_⟩,?_,?_⟩,?_⟩
  · exact ((congrArg State.sp ambient).trans h.sp).trans (frame_eq _ os).symm
  · exact (congrArg State.vregs ambient).trans c.vector
  · exact (congrArg State.tpidrEl0 ambient).trans c.thread
  · exact (congrArg State.fpsr ambient).trans c.fpsr
  · exact ⟨(keeps 18 (by decide)).trans c.reserved.1,rfl⟩
  · exact (keeps 25 (by decide)).trans c.x25
  · exact (keeps 26 (by decide)).trans c.x26
  · exact (keeps 27 (by decide)).trans c.x27
  · exact (keeps 28 (by decide)).trans c.x28
  · exact (keeps 24 (by decide)).trans c.state
  · exact (keeps 19 (by decide)).trans c.conn
  · exact (keeps 22 (by decide)).trans c.index
  · exact (keeps 23 (by decide)).trans c.saved
  · rw [eq];exact wordWritten _ _ _

end Quic.OnLossTimer.ARM64
