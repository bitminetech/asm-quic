import Proofs.QuicOnStreamWriteARM64Connect

namespace Quic.OnStreamWrite.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamWrite.Registered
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

theorem lookup_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 40 + (-45912) = (buffers a).lookup := by
  have h := call_target e e.link.lookup (-45872) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc]
  exact h.trans e.located.lookup.symm

theorem alloc_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 144 + (-47280) = (buffers a).alloc := by
  have h := call_target e e.link.alloc (-47136) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc]
  exact h.trans e.located.alloc.symm

theorem copy_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 188 + (-47516) = (buffers a).copy := by
  have h := call_target e e.link.copy (-47328) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc]
  exact h.trans e.located.copy.symm

theorem reset_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 260 + (252) = (buffers a).reset := by
  have h := call_target e e.link.reset (512) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc]
  exact h.trans e.located.reset.symm

end Quic.OnStreamWrite.ARM64
