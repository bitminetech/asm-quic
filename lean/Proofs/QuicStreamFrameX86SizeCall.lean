import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameX86GateImage
import Proofs.QuicStreamFrameX86EnterLength

namespace Quic.StreamFrame.X86_64
open X86
open Quic.Baseline Quic.StreamFrame.Registered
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

open Quic.Put24.Contract (Public)
variable {fit : representable a.b.q}

structure SizedFrame {os : OS} (a : Invocation os) (fit : representable a.b.q) (t : Cpu) : Prop where
  active : Active a t 282
  setup : Setup os.profile a.b fit (bytes a.initial.mem) (bytes t.mem) (saved a.initial) (sizeSlots a.b.q fit)
  pair : LengthPair os.profile a.b fit (bytes t.mem)

def sizeCallLog (α : Type) (p : Profile) (b : Buffers) (calls : Calls p) :
    List (Observation (Sum MayElicit.Contract.Observations (Sum PutLog (Sum Public α)))) :=
  [.step (callEvent p b .dataSize)] ++
    [.nested .length (.inr (.inr (.inl (lengthKey p b calls))))]

theorem sizeCallCost {α : Type} (charge : α → Nat) (p : Profile) (b : Buffers) (calls : Calls p) :
    cost (gateCharge (varintCharge (lengthCharge p charge)))
      (sizeCallLog α p b calls) = 1 + Vput2.Contract.steps p := by
  cases p <;> rfl

theorem sizeCall (e : Loaded l a) (z : LengthImage a) (ring : Load os.profile)
    (rest : Children Cpu) (h : BeforeLength a fit s) :
    ∃ t, Route engine os.profile a.b (gateChildren a ring (varintChildren a (lengthChildren a rest)))
        (sizeCallLog rest.Log os.profile a.b a.calls) s t ∧
      SizedFrame a fit t := by
  obtain ⟨step,grant,stage⟩ := enterLength e z h
  obtain ⟨t,run,post⟩ := grant.invoke e z ring rest
  have after := stage.after e.geometry (by simp [sizeSlots,lengthSlots] <;> decide) post.result
  have act := h.active
  have pc := post.pc
  rw [← lengthLink e] at pc
  refine ⟨t,Route.append (.block step (callScope e .dataSize)) run,?_,after,post.result.pair⟩
  refine ⟨post.framed,pc,after.original,post.sp,?_,?_,?_,?_,?_,?_,post.live,?_,post.ambient.trans act.ambient⟩
  · rw [post.kept];exact act.arena
  · rw [post.kept];exact act.stream
  · rw [post.kept];exact act.request
  · rw [post.kept];exact act.packet
  · rw [post.kept];exact act.output
  · rw [post.kept];exact act.report
  · exact (congrArg Prod.fst post.ambient).trans act.direction

end Quic.StreamFrame.X86_64
