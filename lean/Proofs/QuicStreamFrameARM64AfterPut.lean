import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64BeforePut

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

variable {j : Field} {fit : representable a.b.q}

structure PutResult {os : OS} (a : Invocation os) (fit : representable a.b.q)
    (j : Field) (t : Arm64.State) : Prop where
  active : Active a t (callOffset j.call + 4)
  slots : Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem) (putSlots os.profile (saved a.initial))
  current : Encoded os.profile a.b fit j (bytes t.mem)
  prior : j = .streamOffset → Encoded os.profile a.b fit .streamID (bytes t.mem)
  zero : reg t 0 = 0

noncomputable def fieldLog (α : Type) (p : Profile) (b : Buffers) (calls : Calls p) (j : Field) :
    List (Observation (Sum MayElicit.Contract.Observations (Sum PutLog α))) :=
  [.step (callEvent b j.call)] ++
    [.nested .varint (.inr (.inl (putLog p b (continuation (calls (j.site p))) j)))]

theorem fieldCost {α : Type} (charge : α → Nat) (p : Profile) (b : Buffers) (calls : Calls p) (j : Field) :
    cost (gateCharge (varintCharge charge)) (fieldLog α p b calls j) = 63 := rfl

theorem throughPut (e : Loaded l a) (z : PutImage a) (ring : Load os.profile)
    (rest : Children Arm64.State) (h : BeforePut a fit j s) :
    ∃ t, Route engine os.profile a.b (gateChildren a ring (varintChildren a rest))
        (fieldLog rest.Log os.profile a.b a.calls j) s t ∧
      PutResult a fit j t := by
  obtain ⟨step,grant,stage⟩ := enterPut e z h
  obtain ⟨t,run,post⟩ := grant.invoke e z ring rest
  have slots := post.result.preserve stage.bank e.geometry (savedOutside a.initial os)
  have prior : j = .streamOffset → Encoded os.profile a.b fit .streamID (bytes t.mem) := by
    intro eq
    subst j
    exact post.result.first (stage.prior rfl) e.geometry
  have act := h.active
  have pc := post.pc
  rw [← putLink e j] at pc
  refine ⟨t,Route.append (.block step (callScope e j.call)) run,?_,slots,
    post.result.toEncoded,prior,post.zero⟩
  refine ⟨post.framed,pc,slots.tail,post.sp.trans act.sp,?_,?_,?_,?_,?_,?_,post.live,
    post.vectors.trans act.vectors,?_⟩
  · exact (post.kept 27 (by decide)).trans act.arena
  · exact (post.kept 20 (by decide)).trans act.stream
  · exact (post.kept 22 (by decide)).trans act.request
  · exact (post.kept 23 (by decide)).trans act.packet
  · exact (post.kept 21 (by decide)).trans act.output
  · exact (post.kept 25 (by decide)).trans act.report
  · exact (post.kept 18 (by decide)).trans act.platform

end Quic.StreamFrame.ARM64
