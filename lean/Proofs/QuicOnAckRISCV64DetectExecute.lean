import Proofs.QuicOnAckDetectData
import Proofs.QuicOnAckRISCV64DetectLoad
import Proofs.QuicDetectLossRISCV64

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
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

variable {slots : List (Nat × Address)} {v : Address}
open Quic.StreamFree.Registered (readsImage)

variable {t : RAMMachine}
open Quic.DetectLoss.Registered (Ring)
variable {x : DetectLoss.Expected.Input} {r : Ring}

variable {z : DetectEnv a} {b : DetectLoss.Machine.RISCV64.Invocation} {es : DetectLog}


structure DetectorCall (a : Invocation) (s : RAMMachine) (x : DetectLoss.Expected.Input) (r : Ring)
    (b : DetectLoss.Machine.RISCV64.Invocation) : Prop extends DetectContext a s b where
  config : b.input.x = x
  ring : b.input.ring = r
  connection : b.input.c = a.b.conn
  heap : DetectLoss.Registered.Storage b.input

theorem DetectContext.agree {b' : DetectLoss.Machine.RISCV64.Invocation} (ctx : DetectContext a s b)
    (ctx' : DetectContext a s b') (stable : DetectStable a s)
    (raw : DetectLoss.Machine.RISCV64.rawReturn b' (z.grant ctx' stable).deploy t) :
    DetectLoss.Machine.RISCV64.rawReturn b (z.grant ctx stable).deploy t := by
  have init := ctx.initial.trans ctx'.initial.symm
  have caller := ctx.caller.trans ctx'.caller.symm
  have size : b.extent = b'.extent :=
    congrArg DetectLoss.Registered.Buffers.extent (ctx.storage.trans ctx'.storage.symm)
  have phys := ctx.physical.trans ctx'.physical.symm
  have foot := ctx.footprint.trans ctx'.footprint.symm
  cases b
  cases b'
  cases init
  cases caller
  cases size
  cases phys
  cases foot
  unfold DetectLoss.Machine.RISCV64.rawReturn at raw ⊢
  refine ⟨?_,raw.2⟩
  have steps : DetectLoss.Machine.RISCV64.stepAt _ (z.grant ctx' stable).deploy =
      DetectLoss.Machine.RISCV64.stepAt _ (z.grant ctx stable).deploy := by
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
          exact ⟨place,v,⟨hc.initial,hc.caller,hc.storage,hc.physical,hc.footprint⟩,⟨frame.regs,frame.ram,frame.retains⟩,run⟩
  rw [← steps]
  exact raw.1

theorem DetectRun.unique {v : RAMMachine} (h : DetectRun z s es t)
    (other : detectRaw z s v) : t = v := by
  obtain ⟨b,ctx,stable,ready,run,_⟩ := h
  obtain ⟨b',ctx',_,raw⟩ := other
  obtain ⟨_,done⟩ := DetectLoss.Machine.RISCV64.arbitrary ready run
  exact done.path.unique ready.loaded done.abi (ctx.agree (z := z) ctx' stable raw)

structure Detection (z : DetectEnv a) (x : DetectLoss.Expected.Input) (r : Ring)
    (s : RAMMachine) (b : DetectLoss.Machine.RISCV64.Invocation) (es : DetectLog) (t : RAMMachine) : Prop where
  context : DetectorCall a s x r b
  stable : DetectStable a s
  ready : DetectLoss.Machine.RISCV64.Ready (a.calls (Call.detect.index .linuxRV)) b (z.grant context.toDetectContext stable).deploy
  completed : DetectLoss.Machine.RISCV64.Completed b (z.grant context.toDetectContext stable).deploy es t

theorem AtDetect.execute (h : AtDetect a m slots v s) (e : Loaded l a)
    (code : DetectImage a) (z : DetectEnv a) (node : NodeTable a.b m)
    (space : x.space = v.toNat) (data : DetectInput .linuxRV a.b x r m) :
    ∃ b es t, Detection z x r s b es t := by
  obtain ⟨b,ctx,heap,conn,config,ring⟩ := h.make e (h.bank.detector e.geometry node space data)
  let g := z.grant ctx h.stable
  have ready : DetectLoss.Machine.RISCV64.Ready (a.calls (Call.detect.index .linuxRV)) b g.deploy := by
    refine ⟨h.loaded e code ctx,heap,?_,g.image,g.cc⟩
    intro j hj
    rw [ctx.initial]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact h.frame.present _ (by decide) (e.registers _ (by decide))
  obtain ⟨es,t,done⟩ := DetectLoss.Machine.RISCV64.total ready
  exact ⟨b,es,t,⟨ctx,config,ring,conn,heap⟩,h.stable,ready,done⟩

theorem Detection.run (d : Detection z x r s b es t) : DetectRun z s es t :=
  ⟨b,d.context.toDetectContext,d.stable,d.ready,
    d.completed.path.raw d.ready.loaded d.completed.abi,d.completed.path,d.completed.limit⟩

theorem Detection.raw (d : Detection z x r s b es t) : detectRaw z s t :=
  ⟨b,d.context.toDetectContext,d.stable,d.completed.path.raw d.ready.loaded d.completed.abi⟩

theorem Detection.effect (d : Detection z x r s b es t) :
    DetectLoss.Registered.Effect a.b.extent a.b.conn x (arenaBytes a.b (bytes a s)) (arenaBytes a.b (bytes a t)) := by
  have effect := d.completed.result
  unfold DetectLoss.Machine.RISCV64.arena at effect
  rw [d.context.storage,d.context.connection,d.context.config,d.context.initial] at effect
  unfold DetectLoss.Machine.RISCV64.bytes at effect
  rw [d.context.physical] at effect
  exact effect

theorem Detection.bound (d : Detection z x r s b es t) :
    DetectLoss.Machine.RISCV64.count es ≤ DetectLoss.Registered.budget (detectBuffers .linuxRV a.b) x := by
  have lim := d.completed.limit
  rw [d.context.storage,d.context.config] at lim
  exact lim

theorem Detection.sameTrace {a' : Invocation} {z' : DetectEnv a'} {y : DetectLoss.Expected.Input}
    {r' : Ring} {b' : DetectLoss.Machine.RISCV64.Invocation} {s' t' : RAMMachine} {fs : DetectLog}
    (d : Detection z x r s b es t) (d' : Detection z' y r' s' b' fs t')
    (same : DetectLoss.Registered.Agrees .linuxRV b.input b'.input) : es = fs := by
  apply DetectLoss.Machine.RISCV64.Completed.sameTrace _ d.ready.loaded d'.ready.loaded d.completed d'.completed
  exact same

end Quic.OnAck.RISCV64
