import Proofs.QuicRecordSentARM64Connect

namespace Quic.RecordSent.ARM64

open Arm64
open Quic.Baseline Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.StreamFree.Registered (Child)

theorem call_target (e : Loaded load a) {edge : Edge} {target : Address}
    {callee : Load os.profile} (child : Child load callee target edge)
    (delta : Address) (eq : (linkMap os.profile).entry + delta = target) :
    (buffers a).entry + delta = callee.actualEntry := by
  have entry : (buffers a).entry = load.actualEntry := e.located.entry
  rw [entry,load.entryIdentity,e.incoming.1,callee.entryIdentity,child.1,child.2.2,← eq]
  ac_rfl

theorem record_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 48 + (-96) = (buffers a).record := by
  have h := call_target e e.link.record (-48) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc]
  exact h.trans e.located.record.symm

theorem copy_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 144 + (-41712) = (buffers a).copy := by
  have h := call_target e e.link.copy (-41568) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc]
  exact h.trans e.located.copy.symm

theorem space_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 188 + (-2332) = (buffers a).space := by
  have h := call_target e e.link.space (-2144) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc]
  exact h.trans e.located.space.symm

theorem timer_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 228 + (3292) = (buffers a).timer := by
  have entry : (buffers a).entry = load.actualEntry := e.located.entry
  have delta : (linkMap os.profile).entry + (3520) = (linkMap os.profile).timerEntry := by
    cases os <;> decide +kernel
  rw [entry,load.entryIdentity,e.incoming.1,e.located.timer,
    SetLossTimer.RFC9002.Registered.Load.base,e.link.slide,← e.link.timer,← delta]

  bv_omega

end Quic.RecordSent.ARM64
