import Proofs.QuicFramesOutRISCV64AckFinish

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt written)
variable {n : Nat} {flags : UInt64}

theorem ackTailScope (e : Loaded l a) : Scoped .linuxRV a.b (ackTail a.b) := by
  unfold ackTail
  refine (ackTestScope e).append ?_
  split
  · exact .empty
  · exact ((ackMoveScope e).append (ackResetScope e)).append (clearAckScope e)

noncomputable def ackEmission (α : Type) (b : Buffers) (es : AckLog) :
    List (Observation (Sum PendingLog (Sum AckLog α))) :=
  (((ackSetupLog b).map Observation.step ++ [.step (callEvent b .ack)]) ++
    [.nested .ack (.inr (.inl es))]) ++ (ackTail b).map Observation.step

noncomputable def ackOptional (α : Type) (b : Buffers) (g : Geometry .linuxRV b) :
    List (Observation (Sum PendingLog (Sum AckLog α))) :=
  if wantsAck b then
    match shape : b.ranges with
    | [] => []
    | first::rest => ackEmission α b (ackHistory b (g.ranges first rest shape))
  else []

theorem ackPresent (α : Type) (g : Geometry .linuxRV a.b) (send : wantsAck a.b = true)
    {f : AckFrame.Interval} {rs : List AckFrame.Interval} (shape : a.b.ranges = f::rs) :
    ackOptional α a.b g =
      ackEmission α a.b (ackHistory a.b (g.ranges f rs shape)) := by
  unfold ackOptional
  rw [if_pos send]
  split
  · next h => rw [shape] at h;cases h
  · next first rest h => rw [shape] at h;cases h;rfl

noncomputable def ackTrace (α : Type) (a : Invocation) (g : Geometry .linuxRV a.b) :=
  decisionTrace (Sum AckLog α) a ++ ackOptional α a.b g

theorem throughAck (e : Loaded l a) (pending : PendingImage a) (z : AckImage a)
    (rest : Children RAMMachine) (phase : a.b.phase ≠ 3) :
    ∃ t, Route engine .linuxRV a.b (pendingChildren a (ackChildren a z rest))
        (ackTrace rest.Log a e.geometry) a.initial t ∧
      Live l a t 474 (afterAck a.b (bytes a a.initial)) := by
  obtain ⟨u,path,h⟩ := decideAck e pending (ackChildren a z rest) phase
  unfold ackTrace
  cases send : wantsAck a.b with
  | false =>
    rw [if_neg (by simp [send])] at h
    rw [ackOptional,if_neg (by simp [send]),List.append_nil,afterAck,skipAck _ _ send]
    exact ⟨u,path,h.live e⟩
  | true =>
    rw [if_pos send] at h
    obtain ⟨f,rs,shape,_⟩ := sendAck a.b (bytes a a.initial) send
    rw [ackPresent rest.Log e.geometry send shape]
    obtain ⟨v,prep,child,r,act,rfl⟩ := launchAck e z (pendingChildren a (ackChildren a z rest)) h
    obtain ⟨w,call,done⟩ := child.run e z rest shape
    have back := ackBack act e child done
    have reply := child.reply e shape done
    obtain ⟨t,tail,live⟩ := ackFinish e back send reply
    exact ⟨t,.append path (.append (.append prep call) (.block tail (ackTailScope e))),live⟩

theorem ackTraceEqual (α : Type) {d : Invocation} (same : a.b = d.b)
    (metadata : streamSchedule a = streamSchedule d)
    (g : Geometry .linuxRV a.b) (q : Geometry .linuxRV d.b) :
    ackTrace α a g = ackTrace α d q := by
  unfold ackTrace
  rw [decisionEqual _ same metadata]
  have eq {b c : Buffers} (u : Geometry .linuxRV b) (v : Geometry .linuxRV c)
      (h : b = c) : ackOptional α b u = ackOptional α c v := by
    subst c;rfl
  rw [eq g q same]

end Quic.FramesOut.RISCV64
