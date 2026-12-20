import Proofs.QuicStreamFramePublished
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64Header

namespace Quic.StreamFrame.ARM64
open Quic.Baseline Quic.StreamFrame.Registered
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
variable {ring : Load os.profile}

structure ToReport {os : OS} (a : Invocation os) (fit : representable a.b.q) (s : Arm64.State) : Prop where
  exitAt : ExitAt a s 460
  published : Published os.profile a.b fit (bytes a.initial.mem) (bytes s.mem)
  report : reg s 25 = a.b.report
  count : reg s 26 = lengthValue a.b.q fit
  total : reg s 24 = frameSize a.b.q fit
  success : reg s 0 = 0

variable {fit : representable a.b.q}

def sentLog {α : Type} (p : Profile) (b : Buffers) (pre : List (Observation α)) :=
  pre ++ (reportLog b).map Observation.step ++ (restoreLog p b).map Observation.step

theorem sentCost {α : Type} (p : Profile) (b : Buffers) (pre : List (Observation α)) (charge : α → Nat) :
    cost charge (sentLog p b pre) ≤ cost charge pre + 20 := by
  rw [sentLog,costAppend,costAppend,costSteps,costSteps,Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl) _

theorem finishSent (e : Loaded l a) {c : Children Arm64.State} {pre : List (Observation c.Log)}
    (head : Route engine os.profile a.b c pre a.initial s)
    (h : ToReport a fit s) :
    ∃ t, Complete a c (sentLog os.profile a.b pre) t := by
  obtain ⟨u,stores,ready,status,mem⟩ := reportExit e c h.exitAt h.report h.count h.total h.success
  obtain ⟨t,leave,abi,result,same⟩ := epilogue e ready c status
  have run := (head.append stores).append leave
  have endAt := run.complete e.geometry.separate deterministic (congrArg some abi.1)
  refine ⟨t,run,endAt.1,endAt.2,abi,?_,?_⟩
  · rw [h.published.success];exact result
  · rw [same]
    exact h.published.report e.geometry mem

end Quic.StreamFrame.ARM64
