import Proofs.QuicOnMaxStreamDataARM64Push
import Proofs.QuicOnMaxStreamDataRequest

namespace Quic.OnMaxStreamData.ARM64

open Arm64
open Quic.Baseline Quic.OnMaxStreamData.Registered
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

theorem peer_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 40 + (-1480) = (buffers a).peer.entry := by
  have h := call_target e e.link.peer (-1440) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc]
  exact h.trans e.located.peer.entry.symm

theorem child_stack (a : Invocation os) :
    frameBase (buffers a) = a.b.childSP os.profile := by
  unfold buffers
  rw [frame_eq _ os,Buffers.childSP]
  cases os <;> change _ = _ - 0 <;> bv_omega

end Quic.OnMaxStreamData.ARM64
