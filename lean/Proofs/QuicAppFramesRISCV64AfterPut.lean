import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesRISCV64GateImage
import Proofs.QuicAppFramesRISCV64BeforePut

noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AppFrames.Registered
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

variable {j : Field} {m : Bytes} {n : Nat}
open Quic.Put24.Contract (Profile)

structure PutResult (l : Load .linuxRV) (a : Invocation) (m : Bytes) (n : Nat)
    (j : Field) (t : RAMMachine) : Prop where
  active : Active l a t (callOffset j.call + 4) n
  slots : Installed .linuxRV a.b m (bytes a t) (controlSlots a)
  current : Encoded .linuxRV a.b j (bytes a t)
  zero : HasWord t 10 0
  retirement : j = .retire → HasWord t 22 a.b.q.sequence.toBitVec

noncomputable def fieldLog (α : Type) (b : Buffers) (calls : Calls .linuxRV) (j : Field) :
    List (Observation (Sum MayElicit.Contract.Observations (Sum PutLog α))) :=
  [.step (callEvent b j.call)] ++
    [.nested .varint (.inr (.inl (putLog .linuxRV b (continuation (calls (j.site .linuxRV))) j)))]

theorem fieldCost {α : Type} (charge : α → Nat) (b : Buffers) (calls : Calls .linuxRV) (j : Field) :
    cost (gateCharge (varintCharge charge)) (fieldLog α b calls j) = 63 := rfl

theorem throughPut (e : Loaded l a) (z : PutImage a) (ring : Load .linuxRV)
    (rest : Children RAMMachine) (h : BeforePut l a m n j s) :
    ∃ t, Route engine .linuxRV a.b (gateChildren a ring (varintChildren a z rest))
        (fieldLog rest.Log a.b a.calls j) s t ∧
      PutResult l a m n j t := by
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
    have keep : HasWord (callStep l.actualEntry (callOffset j.call) (a.b.child j.call.kind) s) 22 _ := (h.retirement he).callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),post.kept _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact keep
  rw [resume,e.located.entry] at pc
  refine ⟨⟨pc,post.framed⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have keep : HasWord (callStep l.actualEntry (callOffset j.call) (a.b.child j.call.kind) s) 2 _ := act.sp.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),post.kept _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact keep
  · have keep : HasWord (callStep l.actualEntry (callOffset j.call) (a.b.child j.call.kind) s) 25 _ := act.arena.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),post.kept _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact keep
  · have keep : HasWord (callStep l.actualEntry (callOffset j.call) (a.b.child j.call.kind) s) 21 _ := act.packet.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),post.kept _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact keep
  · have keep : HasWord (callStep l.actualEntry (callOffset j.call) (a.b.child j.call.kind) s) 9 _ := act.connection.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),post.kept _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact keep
  · have keep : HasWord (callStep l.actualEntry (callOffset j.call) (a.b.child j.call.kind) s) 19 _ := act.cursor.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),post.kept _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact keep
  · have keep : HasWord (callStep l.actualEntry (callOffset j.call) (a.b.child j.call.kind) s) 20 _ := act.limit.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),post.kept _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact keep
  · have keep : HasWord (callStep l.actualEntry (callOffset j.call) (a.b.child j.call.kind) s) 26 _ := act.report.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),post.kept _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact keep
  · have keep : HasWord (callStep l.actualEntry (callOffset j.call) (a.b.child j.call.kind) s) 24 _ := act.space.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),post.kept _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact keep
  · have keep : HasWord (callStep l.actualEntry (callOffset j.call) (a.b.child j.call.kind) s) 27 _ := act.start.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),post.kept _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact keep

end Quic.AppFrames.RISCV64
