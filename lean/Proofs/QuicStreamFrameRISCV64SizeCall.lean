import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64EnterLength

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

open Quic.Put24.Contract (Profile Public)
variable {fit : representable a.b.q}

structure SizedFrame (l : Load .linuxRV) (a : Invocation) (fit : representable a.b.q) (t : RAMMachine) : Prop where
  active : Active l a t 206
  setup : Setup .linuxRV a.b fit (bytes a a.initial) (bytes a t) (saved a.initial) (sizeSlots a.b.q fit)
  pair : LengthPair .linuxRV a.b fit (bytes a t)
  count : HasWord t 24 (lengthValue a.b.q fit)
  total : HasWord t 22 (frameSize a.b.q fit)

def sizeCallLog (α : Type) (b : Buffers) (calls : Calls .linuxRV) :
    List (Observation (Sum MayElicit.Contract.Observations (Sum PutLog (Sum Public α)))) :=
  [.step (callEvent b .dataSize)] ++
    [.nested .length (.inr (.inr (.inl (lengthKey .linuxRV b calls))))]

theorem sizeCallCost {α : Type} (charge : α → Nat) (b : Buffers) (calls : Calls .linuxRV) :
    cost (gateCharge (varintCharge (lengthCharge .linuxRV charge)))
      (sizeCallLog α b calls) = 1 + Vput2.Contract.steps .linuxRV := by
  rfl

theorem sizeCall (e : Loaded l a) (z : LengthImage a) (put : PutImage a) (ring : Load .linuxRV)
    (rest : Children RAMMachine) (h : BeforeLength l a fit s) :
    ∃ t, Route engine .linuxRV a.b (gateChildren a ring (varintChildren a put (lengthChildren a rest)))
        (sizeCallLog rest.Log a.b a.calls) s t ∧
      SizedFrame l a fit t := by
  obtain ⟨step,grant,stage⟩ := enterLength e z h
  obtain ⟨t,run,post⟩ := grant.invoke e z put ring rest
  have after := stage.after e.geometry (by simp [sizeSlots,lengthSlots] <;> decide) post.result
  have act := h.active
  have pc := post.pc
  rw [← lengthLink e] at pc
  refine ⟨t,Route.append (.block step (callScope e .dataSize)) run,?_,after,post.result.pair,?_,?_⟩
  rw [resume,e.located.entry] at pc
  refine ⟨⟨pc,post.framed⟩,after.original,?_,?_,?_,?_,?_,?_,?_⟩
  · have keep : HasWord (callStep l.actualEntry (callOffset Call.dataSize) (a.b.child .length) s) 2 _ := act.sp.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),post.kept _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact keep
  · have keep : HasWord (callStep l.actualEntry (callOffset Call.dataSize) (a.b.child .length) s) 25 _ := act.arena.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),post.kept _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact keep
  · have keep : HasWord (callStep l.actualEntry (callOffset Call.dataSize) (a.b.child .length) s) 18 _ := act.stream.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),post.kept _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact keep
  · have keep : HasWord (callStep l.actualEntry (callOffset Call.dataSize) (a.b.child .length) s) 20 _ := act.request.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),post.kept _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact keep
  · have keep : HasWord (callStep l.actualEntry (callOffset Call.dataSize) (a.b.child .length) s) 21 _ := act.packet.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),post.kept _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact keep
  · have keep : HasWord (callStep l.actualEntry (callOffset Call.dataSize) (a.b.child .length) s) 19 _ := act.output.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),post.kept _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact keep
  · have keep : HasWord (callStep l.actualEntry (callOffset Call.dataSize) (a.b.child .length) s) 23 _ := act.report.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),post.kept _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact keep
  · have keep : HasWord (callStep l.actualEntry (callOffset Call.dataSize) (a.b.child .length) s) 24 _ := h.count.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),post.kept _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact keep
  · have keep : HasWord (callStep l.actualEntry (callOffset Call.dataSize) (a.b.child .length) s) 22 _ := h.total.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),post.kept _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact keep

end Quic.StreamFrame.RISCV64
