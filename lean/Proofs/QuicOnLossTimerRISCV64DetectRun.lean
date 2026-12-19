import Proofs.QuicOnLossTimerRISCV64DetectUnique
import Proofs.QuicDetectLossRISCV64
import Proofs.QuicOnLossTimerWords

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}


open Quic.DetectLoss.Registered (Ring)
variable {x : DetectLoss.Expected.Input} {r : Ring}

variable {z : DetectEnv a} {b : DetectLoss.Machine.RISCV64.Invocation} {es : DetectLog}


theorem DetectStart.admitted (h : DetectStart a q s) (e : Loaded load a) (z : DetectEnv a)
    (c : DetectorCall a s x r b) :
    DetectLoss.Machine.RISCV64.Ready (a.calls 1) b (z.grant c.toDetectContext h.stable).deploy := by
  let g := z.grant c.toDetectContext h.stable
  refine ⟨h.loaded e z c.toDetectContext,c.heap,?_,g.image,g.cc⟩
  intro j hj
  rw [c.initial]
  apply h.known e z
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

structure Detection (z : DetectEnv a) (x : DetectLoss.Expected.Input) (r : Ring)
    (s : RAMMachine) (b : DetectLoss.Machine.RISCV64.Invocation) (es : DetectLog) (t : RAMMachine) : Prop where
  context : DetectorCall a s x r b
  stable : DetectStable a s
  ready : DetectLoss.Machine.RISCV64.Ready (a.calls 1) b (z.grant context.toDetectContext stable).deploy
  completed : DetectLoss.Machine.RISCV64.Completed b (z.grant context.toDetectContext stable).deploy es t

theorem DetectStart.execute (h : DetectStart a q s) (e : Loaded load a) (z : DetectEnv a)
    (data : LossInput .linuxRV a.b q x r (original a)) :
    ∃ b es t, Detection z x r s b es t := by
  obtain ⟨b,c⟩ := h.prepare e data
  have ready := h.admitted e z c
  obtain ⟨es,t,done⟩ := DetectLoss.Machine.RISCV64.total ready
  exact ⟨b,es,t,c,h.stable,ready,done⟩

theorem Detection.run (d : Detection z x r s b es t) : DetectRun z s es t :=
  ⟨b,d.context.toDetectContext,d.stable,d.ready,
    d.completed.path.raw d.ready.loaded d.completed.abi,d.completed.path,d.completed.limit⟩

theorem Detection.raw (d : Detection z x r s b es t) : detectRaw z s t :=
  ⟨b,d.context.toDetectContext,d.stable,d.completed.path.raw d.ready.loaded d.completed.abi⟩

theorem Detection.effect (d : Detection z x r s b es t) :
    DetectLoss.Registered.Effect a.b.extent a.b.conn x (nodeData a.b (bytes a s)) (nodeData a.b (bytes a t)) := by
  have effect := d.completed.result
  unfold DetectLoss.Machine.RISCV64.arena at effect
  rw [d.context.storage,d.context.connection,d.context.config,d.context.initial] at effect
  unfold DetectLoss.Machine.RISCV64.bytes at effect
  rw [d.context.physical] at effect
  exact effect

theorem Detection.bound (d : Detection z x r s b es t) :
    DetectLoss.Machine.RISCV64.count es ≤ DetectLoss.Registered.budget (detector .linuxRV a.b) x := by
  have lim := d.completed.limit
  rw [d.context.storage,d.context.config] at lim
  exact lim

theorem Detection.sameTrace {a' : Invocation} {z' : DetectEnv a'} {y : DetectLoss.Expected.Input}
    {r' : Ring} {b' : DetectLoss.Machine.RISCV64.Invocation} {s' t' : RAMMachine} {fs : DetectLog}
    (d : Detection z x r s b es t) (d' : Detection z' y r' s' b' fs t')
    (same : DetectLoss.Registered.Agrees .linuxRV b.input b'.input) : es = fs := by
  apply DetectLoss.Machine.RISCV64.Completed.sameTrace _ d.ready.loaded d'.ready.loaded d.completed d'.completed
  exact same

end Quic.OnLossTimer.RISCV64
