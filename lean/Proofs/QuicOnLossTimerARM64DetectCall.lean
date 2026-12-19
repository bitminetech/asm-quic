import Proofs.QuicOnLossTimerARM64DetectSend
import Expected.QuicOnLossTimerARM64DetectEnv
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}


open Quic.DetectLoss.Registered (Ring)
variable {x : DetectLoss.Expected.Input} {r : Ring}


theorem detect_entry (e : Loaded load a) :
    (detectLoad a).actualEntry = a.b.child .detect := by
  cases os <;> exact e.bound.detectEntry

theorem detect_return (e : Loaded load a) :
    (detector os.profile a.b).ret = DetectLoss.Registered.continuation (detectLoad a) := by
  cases os <;> exact e.bound.detectReturn

theorem DetectStart.stable (h : DetectStart a q s) : DetectStable a s :=
  ⟨MemoryFrame.outside h.framed,MemoryFrame.perm h.framed⟩

structure DetectorCall (a : Invocation os) (s : State) (x : DetectLoss.Expected.Input) (r : Ring)
    (b : DetectLoss.Machine.ARM64.Invocation (detectOS os)) : Prop extends DetectContext a s b where
  config : b.input.x = x
  ring : b.input.ring = r
  connection : b.input.c = a.b.conn
  heap : DetectLoss.Registered.Storage b.input

theorem DetectStart.prepare (h : DetectStart a q s) (e : Loaded load a)
    (data : LossInput os.profile a.b q x r (original a)) :
    ∃ b, DetectorCall a s x r b := by
  let layout : DetectLoss.Registered.Buffers := ⟨(detectLoad a).actualEntry,
    reg s 0,reg s 1,s.sp,reg s 30,a.b.extent⟩
  have eq : layout = detector os.profile a.b := by
    unfold layout
    rw [detect_entry e]
    rw [h.conn,h.arg,h.link,h.sp]
    have same : a.b.childSP os.profile = a.b.fp os.profile := by cases os <;> exact BitVec.sub_zero _
    unfold detector
    rw [same];rfl
  have args : ∃ i : DetectLoss.Registered.Input (bytes s.mem) layout,
      i.x = x ∧ i.ring = r ∧ i.c = a.b.conn ∧ DetectLoss.Registered.Storage i := by
    rw [eq]
    exact ⟨detectorInput e.geometry h.args data,rfl,rfl,rfl,detectorStorage e.geometry h.args data⟩
  obtain ⟨i,hx,hr,hc,heap⟩ := args
  let b : DetectLoss.Machine.ARM64.Invocation (detectOS os) := ⟨s,detectLoad a,a.b.extent,i⟩
  exact ⟨b,⟨⟨rfl,rfl,eq⟩,hx,hr,hc,heap⟩⟩

end Quic.OnLossTimer.ARM64
