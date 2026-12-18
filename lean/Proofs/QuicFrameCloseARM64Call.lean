import Proofs.QuicFrameCloseARM64Connect

namespace Quic.FrameClose.ARM64

open Arm64
open Quic.Baseline Quic.FrameClose.Registered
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

theorem decoder_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 36 + (-1492) = (buffers a).decoder := by
  have h := call_target e e.link.decoder (-1456) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc]
  exact h.trans e.located.decoder.symm

theorem drain_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 104 + (-21048) = (buffers a).drain := by
  have entry : (buffers a).entry = load.actualEntry := e.located.entry
  have delta : (linkMap os.profile).entry + (-20944) = (linkMap os.profile).drainEntry := by
    cases os <;> decide +kernel
  rw [entry,load.entryIdentity,e.incoming.1,e.located.drain,
    ConnDrain.Linked.Load.base,e.link.slide,← e.link.drain,← delta]

  bv_omega

end Quic.FrameClose.ARM64
