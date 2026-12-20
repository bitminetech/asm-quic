import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64EnterLength

namespace Quic.StreamFrame.ARM64
open Quic.Baseline Quic.StreamFrame.Registered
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

open Quic.Put24.Contract (Public)
variable {fit : representable a.b.q}

structure SizedFrame {os : OS} (a : Invocation os) (fit : representable a.b.q) (t : Arm64.State) : Prop where
  active : Active a t 268
  setup : Setup os.profile a.b fit (bytes a.initial.mem) (bytes t.mem) (saved a.initial) (sizeSlots a.b.q fit)
  pair : LengthPair os.profile a.b fit (bytes t.mem)
  count : reg t 26 = lengthValue a.b.q fit
  total : reg t 24 = frameSize a.b.q fit

def sizeCallLog (α : Type) (p : Profile) (b : Buffers) (calls : Calls p) :
    List (Observation (Sum MayElicit.Contract.Observations (Sum PutLog (Sum Public α)))) :=
  [.step (callEvent b .dataSize)] ++
    [.nested .length (.inr (.inr (.inl (lengthKey p b calls))))]

theorem sizeCallCost {α : Type} (charge : α → Nat) (p : Profile) (b : Buffers) (calls : Calls p) :
    cost (gateCharge (varintCharge (lengthCharge p charge)))
      (sizeCallLog α p b calls) = 1 + Vput2.Contract.steps p := by
  cases p <;> rfl

theorem sizeCall (e : Loaded l a) (z : LengthImage a) (ring : Load os.profile)
    (rest : Children Arm64.State) (h : BeforeLength a fit s) :
    ∃ t, Route engine os.profile a.b (gateChildren a ring (varintChildren a (lengthChildren a rest)))
        (sizeCallLog rest.Log os.profile a.b a.calls) s t ∧
      SizedFrame a fit t := by
  obtain ⟨step,grant,stage⟩ := enterLength e h
  obtain ⟨t,run,post⟩ := grant.invoke e z ring rest
  have after := stage.after e.geometry (by simp [sizeSlots,lengthSlots] <;> decide) post.result
  have act := h.active
  have pc := post.pc
  rw [← lengthLink e] at pc
  refine ⟨t,Route.append (.block step (callScope e .dataSize)) run,?_,after,post.result.pair,?_,?_⟩
  refine ⟨post.framed,pc,after.original,post.sp.trans act.sp,?_,?_,?_,?_,?_,?_,post.live,
    post.vectors.trans act.vectors,?_⟩
  · exact (post.kept 27 (by decide)).trans act.arena
  · exact (post.kept 20 (by decide)).trans act.stream
  · exact (post.kept 22 (by decide)).trans act.request
  · exact (post.kept 23 (by decide)).trans act.packet
  · exact (post.kept 21 (by decide)).trans act.output
  · exact (post.kept 25 (by decide)).trans act.report
  · exact (post.kept 18 (by decide)).trans act.platform
  · exact (post.kept 26 (by decide)).trans h.count
  · exact (post.kept 24 (by decide)).trans h.total

end Quic.StreamFrame.ARM64
