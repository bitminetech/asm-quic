import Proofs.QuicStreamOutGateProtect
import Expected.QuicStreamOutX86GateImage
import Proofs.QuicStreamOutX86BeforePut

namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {j : Field} {m : Bytes} {n : Nat}

structure PutResult {os : OS} (a : Invocation os) (m : Bytes) (n : Nat)
    (j : Field) (t : Cpu) : Prop where
  active : Active a t (callOffset j.call + 5) n
  slots : Installed os.profile a.b m (bytes t.mem) (controlSlots a)
  current : Encoded os.profile a.b j (bytes t.mem)
  zero : t.regs.rax = 0

noncomputable def fieldLog (α : Type) (p : Profile) (b : Buffers) (calls : Calls p) (j : Field) :
    List (Observation (Sum MayElicit.Contract.Observations (Sum PutLog α))) :=
  [.step (callEvent p b j.call)] ++
    [.nested .varint (.inr (.inl (putLog p b (continuation (calls (j.site p))) j)))]

theorem fieldCost {α : Type} (charge : α → Nat) (p : Profile) (b : Buffers) (calls : Calls p) (j : Field) :
    cost (gateCharge (varintCharge charge)) (fieldLog α p b calls j) = 63 := rfl

theorem throughPut (e : Loaded l a) (z : PutImage a) (ring : Load os.profile)
    (rest : Children Cpu) (h : BeforePut a m n j s) :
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
    post.result.toEncoded,post.zero⟩
  refine ⟨post.framed,pc,post.sp,?_,?_,?_,?_,?_,?_,post.live,?_,post.ambient.trans act.ambient⟩
  · rw [post.kept];exact act.arena
  · rw [post.kept];exact act.packet
  · rw [post.kept];exact act.stream
  · rw [post.kept];exact act.connection
  · rw [post.kept];exact act.cursor
  · rw [post.kept];exact act.limit
  · exact (congrArg Prod.fst post.ambient).trans act.direction

end Quic.StreamOut.X86_64
