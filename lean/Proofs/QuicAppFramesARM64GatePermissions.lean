import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesARM64GateImage
import Proofs.QuicAppFramesARM64GateRun

namespace Quic.AppFrames.ARM64
variable {ctx : Registered.GateContext}
open Quic.Baseline Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

theorem gatePermissions (e : Loaded l a) (z : GateImage a ring) (h : LiveGate a s ctx) :
    GatePermissions os.profile a.b ring (gateGrant s.mem) := by
  refine ⟨?_,?_,?_⟩
  · intro k mem v live
    exact (Quic.StreamAdvance.ARM64.MemoryFrame.executable h.frame _ _).trans (z.fetch k mem v live)
  · intro v live
    apply h.frame.read e
    have single {b : Region} (hit : b.Contains v) : inside b v 1 := ⟨hit.1,hit.2⟩
    exact live.imp single (Or.imp single (Or.imp single single))
  · intro v live
    exact h.frame.write e v 1 (.inr (.inr (.inr (.inr ⟨live.1,live.2⟩))))

theorem gateBound (e : Loaded l a) (z : GateImage a ring) :
    GateLoad l ring a.b := e.caller ▸ z.binding

theorem gatePosition (e : Loaded l a) (z : GateImage a ring) :
    ring.actualEntry = a.b.child .admission - 0x5c70 ∧
    ring.actualCall = a.b.child .admission + 24 ∧
    GateIsolation os.profile a.b ring (gateBase os.profile a.b + 56) := by
  have bind := gateBound e z
  have pos := bind.position e.incoming.1 e.located e.link
  refine ⟨?_,pos.2.trans (by cases os <;> rfl),
    e.geometry.isolate bind.code pos.2 (d := 56) (by decide) (by decide)⟩
  rw [ring.entryIdentity,bind.target,pos.1,BitVec.sub_eq_add_neg,BitVec.add_assoc,
    BitVec.add_comm ring.slide,← BitVec.add_assoc]
  cases os <;> rfl

theorem gateStackBase (h : LiveGate a s ctx) :
    MayElicit.ARM64Frame.frameBase s = gateBase os.profile a.b := by
  change s.sp-64 = _
  rw [h.sp]; rfl

end Quic.AppFrames.ARM64
