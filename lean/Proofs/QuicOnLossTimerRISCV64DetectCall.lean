import Proofs.QuicOnLossTimerRISCV64DetectSend
import Expected.QuicOnLossTimerRISCV64DetectEnv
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


theorem detect_entry (e : Loaded load a) :
    (a.calls 1).actualEntry = a.b.child .detect := by
  exact e.bound.detectEntry

theorem detect_return (e : Loaded load a) :
    (detector .linuxRV a.b).ret = DetectLoss.Registered.continuation (a.calls 1) := by
  exact e.bound.detectReturn

theorem DetectStart.stable (h : DetectStart a q s) : DetectStable a s :=
  h.framed.1.platform

structure DetectorCall (a : Invocation) (s : RAMMachine) (x : DetectLoss.Expected.Input) (r : Ring)
    (b : DetectLoss.Machine.RISCV64.Invocation) : Prop extends DetectContext a s b where
  config : b.input.x = x
  ring : b.input.ring = r
  connection : b.input.c = a.b.conn
  heap : DetectLoss.Registered.Storage b.input

theorem DetectStart.prepare (h : DetectStart a q s) (e : Loaded load a)
    (data : LossInput .linuxRV a.b q x r (original a)) :
    ∃ b, DetectorCall a s x r b := by
  let layout : DetectLoss.Registered.Buffers := ⟨(a.calls 1).actualEntry,
    reg s .x10,reg s .x11,reg s .x2,reg s .x1,a.b.extent⟩
  have eq : layout = detector .linuxRV a.b := by
    unfold layout
    rw [detect_entry e]
    simp only [reg,h.conn,h.arg,h.sp,h.link,Option.getD_some]
    unfold detector
    rw [show a.b.childSP .linuxRV = a.b.fp .linuxRV from BitVec.sub_zero _];rfl
  have args : ∃ i : DetectLoss.Registered.Input (bytes a s) layout,
      i.x = x ∧ i.ring = r ∧ i.c = a.b.conn ∧ DetectLoss.Registered.Storage i := by
    rw [eq]
    exact ⟨detectorInput e.geometry h.args data,rfl,rfl,rfl,detectorStorage e.geometry h.args data⟩
  obtain ⟨i,hx,hr,hc,heap⟩ := args
  let b : DetectLoss.Machine.RISCV64.Invocation := ⟨s,a.calls 1,a.b.extent,a.physical,a.footprint,i⟩
  exact ⟨b,⟨⟨rfl,rfl,eq,rfl,rfl⟩,hx,hr,hc,heap⟩⟩

end Quic.OnLossTimer.RISCV64
