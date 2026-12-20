import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesARM64GateImage
import Proofs.QuicAppFramesARM64BeforePut

namespace Quic.AppFrames.ARM64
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

variable {j : Field} {m : Bytes} {n : Nat}

structure PutResult {os : OS} (a : Invocation os) (m : Bytes) (n : Nat)
    (j : Field) (t : Arm64.State) : Prop where
  active : Active a t (callOffset j.call + 4) n
  slots : Installed os.profile a.b m (bytes t.mem) (controlSlots a)
  current : Encoded os.profile a.b j (bytes t.mem)
  zero : reg t 0 = 0
  retirement : j = .retire → reg t 24 = a.b.q.sequence.toBitVec

noncomputable def fieldLog (α : Type) (p : Profile) (b : Buffers) (calls : Calls p) (j : Field) :
    List (Observation (Sum MayElicit.Contract.Observations (Sum PutLog α))) :=
  [.step (callEvent b j.call)] ++
    [.nested .varint (.inr (.inl (putLog p b (continuation (calls (j.site p))) j)))]

theorem fieldCost {α : Type} (charge : α → Nat) (p : Profile) (b : Buffers) (calls : Calls p) (j : Field) :
    cost (gateCharge (varintCharge charge)) (fieldLog α p b calls j) = 63 := rfl

theorem throughPut (e : Loaded l a) (z : PutImage a) (ring : Load os.profile)
    (rest : Children Arm64.State) (h : BeforePut a m n j s) :
    ∃ t, Route engine os.profile a.b (gateChildren a ring (varintChildren a rest))
        (fieldLog rest.Log os.profile a.b a.calls j) s t ∧
      PutResult a m n j t := by
  obtain ⟨step,grant,stage⟩ := enterPut e z h
  obtain ⟨t,run,post⟩ := grant.invoke e z ring rest
  have slots := post.result.install e.geometry stage (spaceForOutput a)
  have act := h.active
  have pc := post.pc
  rw [← putLink e j] at pc
  refine ⟨t,Route.append (.block step (callScope e j.call)) run,?_,slots,
    post.result.toEncoded,post.zero,?_⟩
  rotate_left
  ·
    intro he
    exact (post.kept 24 (by decide)).trans (h.retirement he)
  refine ⟨post.framed,pc,post.sp.trans act.sp,?_,?_,?_,?_,?_,?_,?_,?_,post.live,
    post.vectors.trans act.vectors,?_⟩
  · exact (post.kept 27 (by decide)).trans act.arena
  · exact (post.kept 23 (by decide)).trans act.packet
  · exact (post.kept 19 (by decide)).trans act.connection
  · exact (post.kept 21 (by decide)).trans act.cursor
  · exact (post.kept 22 (by decide)).trans act.limit
  · exact (post.kept 25 (by decide)).trans act.start
  · exact (post.kept 28 (by decide)).trans act.report
  · exact (post.kept 26 (by decide)).trans act.space
  · exact (post.kept 18 (by decide)).trans act.platform

end Quic.AppFrames.ARM64
