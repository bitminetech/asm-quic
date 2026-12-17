import Proofs.QuicOnOpenStreamARM64Header

namespace Quic.OnOpenStream.ARM64

open Arm64
open Quic.Baseline Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.StreamFree.Registered (Child)

theorem call_target (e : Loaded load a) {edge : Edge} {target : Address}
    {callee : Load os.profile} (child : Child load callee target edge)
    (delta : Address) (eq : (linkMap os.profile).entry + delta = target) :
    (buffers a).entry + delta = callee.actualEntry := by
  have entry : (buffers a).entry = load.actualEntry := e.located.entry
  rw [entry,load.entryIdentity,e.incoming.1,callee.entryIdentity,child.1,child.2.2,← eq]
  ac_rfl

theorem conn_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 44 + (-45772) = (buffers a).lookup := by
  have h := call_target e e.link.conn (-45728) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc]
  exact h.trans e.located.lookup.symm

theorem create_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 96 + (-864) = (buffers a).create := by
  have h := call_target e e.link.create (-768) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc]
  exact h.trans e.located.create.symm

theorem assign_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 112 + (-240) = (buffers a).assign := by
  have h := call_target e e.link.assign (-128) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc]
  exact h.trans e.located.assign.symm

theorem action_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 144 + (-46144) = (buffers a).action := by
  have h := call_target e e.link.action (-46000) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc]
  exact h.trans e.located.action.symm

end Quic.OnOpenStream.ARM64
