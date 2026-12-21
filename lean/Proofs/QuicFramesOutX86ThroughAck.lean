import Proofs.QuicFramesOutX86AckFinish

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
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
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt written)
variable {n : Nat} {flags : UInt64}

theorem ackTailScope (e : Loaded l a) : Scoped os.profile a.b (ackTail os.profile a.b) := by
  unfold ackTail
  refine (ackTestScope e).append ?_
  split
  · exact .empty
  · exact ((ackMoveScope e).append (ackResetScope e)).append (clearAckScope e)

noncomputable def ackEmission (os : OS) (α : Type) (b : Buffers) (es : AckLog) :
    List (Observation (Sum PendingLog (Sum AckLog α))) :=
  (((ackSetupLog os.profile b).map Observation.step ++ [.step (callEvent os.profile b .ack)]) ++
    [.nested .ack (.inr (.inl es))]) ++ (ackTail os.profile b).map Observation.step

noncomputable def ackOptional (os : OS) (α : Type) (b : Buffers) (g : Geometry os.profile b) :
    List (Observation (Sum PendingLog (Sum AckLog α))) :=
  if wantsAck b then
    match shape : b.ranges with
    | [] => []
    | first::rest => ackEmission os α b (ackHistory os b (g.ranges first rest shape))
  else []

theorem ackPresent (α : Type) (g : Geometry os.profile a.b) (send : wantsAck a.b = true)
    {f : AckFrame.Interval} {rs : List AckFrame.Interval} (shape : a.b.ranges = f::rs) :
    ackOptional os α a.b g =
      ackEmission os α a.b (ackHistory os a.b (g.ranges f rs shape)) := by
  unfold ackOptional
  rw [if_pos send]
  split
  · next h => rw [shape] at h;cases h
  · next first rest h => rw [shape] at h;cases h;rfl

noncomputable def ackTrace (α : Type) (a : Invocation os) (g : Geometry os.profile a.b) :=
  decisionTrace (Sum AckLog α) a ++ ackOptional os α a.b g

theorem throughAck (e : Loaded l a) (pending : PendingImage a) (z : AckImage a)
    (rest : Children Cpu) (phase : a.b.phase ≠ 3) :
    ∃ t, Route engine os.profile a.b (pendingChildren a (ackChildren a z rest))
        (ackTrace rest.Log a e.geometry) a.initial t ∧
      Live a t 608 (afterAck a.b (bytes a.initial.mem)) := by
  obtain ⟨u,path,h⟩ := decideAck e pending (ackChildren a z rest) phase
  unfold ackTrace
  cases send : wantsAck a.b with
  | false =>
    rw [if_neg (by simp [send])] at h
    rw [ackOptional,if_neg (by simp [send]),List.append_nil,afterAck,skipAck _ _ send]
    exact ⟨u,path,h.live e⟩
  | true =>
    rw [if_pos send] at h
    obtain ⟨f,rs,shape,_⟩ := sendAck a.b (bytes a.initial.mem) send
    rw [ackPresent rest.Log e.geometry send shape]
    obtain ⟨v,prep,child,r,act,rfl⟩ := launchAck e z (pendingChildren a (ackChildren a z rest)) h
    obtain ⟨w,call,done⟩ := child.run e z rest shape
    have back := ackBack act e child done
    have reply := child.reply e shape done
    obtain ⟨t,tail,live⟩ := ackFinish e back send reply
    exact ⟨t,.append path (.append (.append prep call) (.block tail (ackTailScope e))),live⟩

theorem ackTraceEqual (α : Type) {d : Invocation os} (same : a.b = d.b)
    (metadata : streamSchedule a = streamSchedule d)
    (g : Geometry os.profile a.b) (q : Geometry os.profile d.b) :
    ackTrace α a g = ackTrace α d q := by
  unfold ackTrace
  rw [decisionEqual _ same metadata]
  have eq {b c : Buffers} (u : Geometry os.profile b) (v : Geometry os.profile c)
      (h : b = c) : ackOptional os α b u = ackOptional os α c v := by
    subst c;rfl
  rw [eq g q same]

end Quic.FramesOut.X86_64
