import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64BeforePut

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {j : Field} {fit : representable a.b.q}
open Quic.Put24.Contract (Profile)

structure PutResult (l : Load .linuxRV) (a : Invocation) (fit : representable a.b.q)
    (j : Field) (t : RAMMachine) : Prop where
  active : Active l a t (callOffset j.call + 4)
  slots : Installed .linuxRV a.b (bytes a a.initial) (bytes a t) (putSlots .linuxRV (saved a.initial))
  current : Encoded .linuxRV a.b fit j (bytes a t)
  prior : j = .streamOffset → Encoded .linuxRV a.b fit .streamID (bytes a t)
  zero : HasWord t 10 0

noncomputable def fieldLog (α : Type) (b : Buffers) (calls : Calls .linuxRV) (j : Field) :
    List (Observation (Sum MayElicit.Contract.Observations (Sum PutLog α))) :=
  [.step (callEvent b j.call)] ++
    [.nested .varint (.inr (.inl (putLog .linuxRV b (continuation (calls (j.site .linuxRV))) j)))]

theorem fieldCost {α : Type} (charge : α → Nat) (b : Buffers) (calls : Calls .linuxRV) (j : Field) :
    cost (gateCharge (varintCharge charge)) (fieldLog α b calls j) = 63 := rfl

theorem throughPut (e : Loaded l a) (z : PutImage a) (ring : Load .linuxRV)
    (rest : Children RAMMachine) (h : BeforePut l a fit j s) :
    ∃ t, Route engine .linuxRV a.b (gateChildren a ring (varintChildren a z rest))
        (fieldLog rest.Log a.b a.calls j) s t ∧
      PutResult l a fit j t := by
  obtain ⟨step,grant,stage⟩ := enterPut e z h
  obtain ⟨t,run,post⟩ := grant.invoke e z ring rest
  have slots := post.result.preserve stage.bank e.geometry (savedOutside a.initial)
  have prior : j = .streamOffset → Encoded .linuxRV a.b fit .streamID (bytes a t) := by
    intro eq
    subst j
    exact post.result.first (stage.prior rfl) e.geometry
  have act := h.active
  have pc := post.pc
  rw [← putLink e j] at pc
  refine ⟨t,Route.append (.block step (callScope e j.call)) run,?_,slots,
    post.result.toEncoded,prior,post.zero⟩
  rw [resume,e.located.entry] at pc
  refine ⟨⟨pc,post.framed⟩,slots.tail,?_,?_,?_,?_,?_,?_,?_⟩
  · have keep : HasWord (callStep l.actualEntry (callOffset j.call) (a.b.child j.call.kind) s) 2 _ := act.sp.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),post.kept _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact keep
  · have keep : HasWord (callStep l.actualEntry (callOffset j.call) (a.b.child j.call.kind) s) 25 _ := act.arena.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),post.kept _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact keep
  · have keep : HasWord (callStep l.actualEntry (callOffset j.call) (a.b.child j.call.kind) s) 18 _ := act.stream.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),post.kept _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact keep
  · have keep : HasWord (callStep l.actualEntry (callOffset j.call) (a.b.child j.call.kind) s) 20 _ := act.request.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),post.kept _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact keep
  · have keep : HasWord (callStep l.actualEntry (callOffset j.call) (a.b.child j.call.kind) s) 21 _ := act.packet.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),post.kept _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact keep
  · have keep : HasWord (callStep l.actualEntry (callOffset j.call) (a.b.child j.call.kind) s) 19 _ := act.output.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),post.kept _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact keep
  · have keep : HasWord (callStep l.actualEntry (callOffset j.call) (a.b.child j.call.kind) s) 23 _ := act.report.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),post.kept _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact keep

end Quic.StreamFrame.RISCV64
