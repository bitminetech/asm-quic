import Proofs.QuicOnAckDetectData
import Proofs.QuicOnAckARM64DetectLoad
import Proofs.QuicDetectLossARM64

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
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
variable {m : Bytes}

variable {slots : List (Nat × Address)} {v : Address}
open Quic.StreamFree.Registered (readsImage)

variable {t : Arm64.State}
open Quic.DetectLoss.Registered (Ring)
variable {x : DetectLoss.Expected.Input} {r : Ring}

variable {z : DetectEnv a} {b : DetectLoss.Machine.ARM64.Invocation os} {es : DetectLog}


structure DetectorCall (a : Invocation os) (s : Arm64.State) (x : DetectLoss.Expected.Input) (r : Ring)
    (b : DetectLoss.Machine.ARM64.Invocation os) : Prop extends DetectContext a s b where
  config : b.input.x = x
  ring : b.input.ring = r
  connection : b.input.c = a.b.conn
  heap : DetectLoss.Registered.Storage b.input

theorem DetectContext.agree {b' : DetectLoss.Machine.ARM64.Invocation os} (ctx : DetectContext a s b)
    (ctx' : DetectContext a s b') (stable : DetectStable a s)
    (raw : DetectLoss.Machine.ARM64.rawReturn b' (z.grant ctx' stable).deploy t) :
    DetectLoss.Machine.ARM64.rawReturn b (z.grant ctx stable).deploy t := by
  have init := ctx.initial.trans ctx'.initial.symm
  have caller := ctx.caller.trans ctx'.caller.symm
  have size : b.extent = b'.extent :=
    congrArg DetectLoss.Registered.Buffers.extent (ctx.storage.trans ctx'.storage.symm)
  cases b
  cases b'
  cases init
  cases caller
  cases size
  unfold DetectLoss.Machine.ARM64.rawReturn at raw ⊢
  refine ⟨?_,raw.2⟩
  have steps : DetectLoss.Machine.ARM64.stepAt _ (z.grant ctx' stable).deploy =
      DetectLoss.Machine.ARM64.stepAt _ (z.grant ctx stable).deploy := by
    funext u v
    apply propext
    apply exists_congr
    intro k
    cases k with
    | none => rfl
    | some site =>
      cases site with
      | space | record | congestion | persistent => rfl
      | retire =>
        constructor <;> rintro ⟨place,v,hc,frame,run⟩ <;>
          exact ⟨place,v,⟨hc.initial,hc.caller,hc.storage⟩,frame,run⟩
  rw [← steps]
  exact raw.1

theorem DetectRun.unique {v : Arm64.State} (h : DetectRun z s es t)
    (other : detectRaw z s v) : t = v := by
  obtain ⟨b,ctx,stable,ready,run,_⟩ := h
  obtain ⟨b',ctx',_,raw⟩ := other
  obtain ⟨_,done⟩ := DetectLoss.Machine.ARM64.arbitrary ready run
  exact done.path.unique ready.loaded done.abi (ctx.agree (z := z) ctx' stable raw)

structure Detection (z : DetectEnv a) (x : DetectLoss.Expected.Input) (r : Ring)
    (s : Arm64.State) (b : DetectLoss.Machine.ARM64.Invocation os) (es : DetectLog) (t : Arm64.State) : Prop where
  context : DetectorCall a s x r b
  stable : DetectStable a s
  ready : DetectLoss.Machine.ARM64.Ready (a.calls (Call.detect.index os.profile)) b (z.grant context.toDetectContext stable).deploy
  completed : DetectLoss.Machine.ARM64.Completed b (z.grant context.toDetectContext stable).deploy es t

theorem AtDetect.execute (h : AtDetect a m slots v s) (e : Loaded l a)
    (code : DetectImage a) (z : DetectEnv a) (node : NodeTable a.b m)
    (space : x.space = v.toNat) (data : DetectInput os.profile a.b x r m) :
    ∃ b es t, Detection z x r s b es t := by
  obtain ⟨b,ctx,heap,conn,config,ring⟩ := h.make e (h.bank.detector e.geometry node space data)
  let g := z.grant ctx h.stable
  have ready : DetectLoss.Machine.ARM64.Ready (a.calls (Call.detect.index os.profile)) b g.deploy := by
    exact ⟨h.loaded e code ctx,heap,g.space,g.lookup,g.pc,g.image,g.cc⟩
  obtain ⟨es,t,done⟩ := DetectLoss.Machine.ARM64.total ready
  exact ⟨b,es,t,⟨ctx,config,ring,conn,heap⟩,h.stable,ready,done⟩

theorem Detection.run (d : Detection z x r s b es t) : DetectRun z s es t :=
  ⟨b,d.context.toDetectContext,d.stable,d.ready,
    d.completed.path.raw d.ready.loaded d.completed.abi,d.completed.path,d.completed.limit⟩

theorem Detection.raw (d : Detection z x r s b es t) : detectRaw z s t :=
  ⟨b,d.context.toDetectContext,d.stable,d.completed.path.raw d.ready.loaded d.completed.abi⟩

theorem Detection.effect (d : Detection z x r s b es t) :
    DetectLoss.Registered.Effect a.b.extent a.b.conn x (arenaBytes a.b (bytes s.mem)) (arenaBytes a.b (bytes t.mem)) := by
  have effect := d.completed.result
  unfold DetectLoss.Machine.ARM64.arena at effect
  rw [d.context.storage,d.context.connection,d.context.config,d.context.initial] at effect
  exact effect

theorem Detection.bound (d : Detection z x r s b es t) :
    DetectLoss.Machine.ARM64.count es ≤ DetectLoss.Registered.budget (detectBuffers os.profile a.b) x := by
  have lim := d.completed.limit
  rw [d.context.storage,d.context.config] at lim
  exact lim

theorem Detection.sameTrace {a' : Invocation os} {z' : DetectEnv a'} {y : DetectLoss.Expected.Input}
    {r' : Ring} {b' : DetectLoss.Machine.ARM64.Invocation os} {s' t' : Arm64.State} {fs : DetectLog}
    (d : Detection z x r s b es t) (d' : Detection z' y r' s' b' fs t')
    (same : DetectLoss.Registered.Agrees os.profile b.input b'.input) : es = fs := by
  apply DetectLoss.Machine.ARM64.Completed.sameTrace _ d.ready.loaded d'.ready.loaded d.completed d'.completed
  cases os <;> exact same

end Quic.OnAck.ARM64
