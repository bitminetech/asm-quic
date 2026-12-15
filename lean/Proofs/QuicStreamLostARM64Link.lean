import Proofs.QuicStreamLostARM64Args
namespace Quic.StreamLoss.ARM64
open Arm64 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : State}

theorem destination (c : Call os) :
    address c.d.b.entry 28 + 64 = c.d.b.target ∧ c.d.b.resume os.profile = address c.d.b.entry 29 := by
  constructor
  · rw [← c.d.loaded.target,c.d.childLoad.entryIdentity,c.d.loaded.callee,
      c.d.loaded.slide,← c.d.loaded.pc,c.d.load.entryIdentity,c.d.loaded.origin]
    cases os <;> simp only [RangesAdd.ARM64.OS.profile,Quic.StreamLost.Linked.entry,RangesAdd.Registered.linkedEntry,address] <;> bv_omega
  · cases os <;> simp only [RangesAdd.ARM64.OS.profile,Buffers.resume,Buffers.callPC,Quic.StreamLost.Linked.branch,Profile.callLength,address] <;> bv_omega

variable {data : Bytes}

def invoke (s : State) (dest link : Address) := (s.writeReg64 .lr link).setPC dest

theorem blAt {j : Nat} {o dest link : Address} (h : At c data j s) (hj : j < words.length)
    (dec : instruction j = .bl o) (target : address c.d.b.entry j + o = dest)
    (ret : link = address c.d.b.entry (j+1)) :
    Route c s [cpu c.d.key j none] (invoke s dest link) ∧
    Ready c data (invoke s dest link) := by
  refine ⟨tick hj h.2 h.1.live h.1.permission.caller dec ?_ trivial ?_,
    h.1.view,h.1.permission,h.1.frame,h.1.live,h.1.sp,h.1.vectors,h.1.platform⟩
  · change Event.caller s.pc none = _
    rw [h.2];rfl
  · change invoke s (s.pc + o) (s.pc+4) = _
    have next : address c.d.b.entry j + 4 = address c.d.b.entry (j+1) := by
      simp only [address,Nat.mul_add,Nat.mul_one,BitVec.ofNat_add,BitVec.add_assoc];rfl
    rw [h.2,target,next,ret]

theorem rangeCall (h : At c c.d.marked 28 s) :
    let t := invoke s c.d.b.target (c.d.b.resume os.profile)
    Route c s [cpu c.d.key 28 none] t ∧ Ready c c.d.marked t :=
  blAt h (by decide) (by decide +kernel) (destination c).1 (destination c).2

end Quic.StreamLoss.ARM64
