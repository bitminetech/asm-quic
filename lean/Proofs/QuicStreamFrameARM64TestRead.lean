import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64Status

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

variable {fit : representable a.b.q} {code : Address}

theorem finishReadFailure (e : Loaded l a) {c : Children Arm64.State} {pre : List (Observation c.Log)}
    (head : Route engine os.profile a.b c pre a.initial s)
    (h : CheckedReader a fit s code) (reach : reachesReader a.b.q fit) (bad : code ≠ 0) :
    ∃ t, Complete a c (invalidReturn os.profile a.b pre) t := by
  have exit := h.exitAt
  rw [if_neg bad] at exit
  obtain ⟨prior,setup,_,effects⟩ := h.memory
  obtain ⟨choice,failed⟩ := effects.failure e.geometry reach setup.bank bad
  obtain ⟨u,stores,ready,status,mem⟩ := invalidExit e c exit
  obtain ⟨t,leave,abi,result,same⟩ := epilogue e ready c status
  have run := (head.append stores).append leave
  have endAt := run.complete e.geometry.separate deterministic (congrArg some abi.1)
  refine ⟨t,run,endAt.1,endAt.2,abi,?_,?_⟩
  · rw [choice];exact result
  · rw [choice,same,mem]
    exact failed

noncomputable def testedLog (α : Type) (p : Profile) (b : Buffers) (calls : Calls p)
    (ring : Load p) (fit : representable b.q) (es : ReaderLog) :=
  readLog α p b calls ring fit es ++ (statusLog b).map Observation.step

theorem throughTest (e : Loaded l a) (gate : GateImage a ring) (z : PutImage a) (size : LengthImage a)
    (image : ReaderImage a) (rest : Children Arm64.State) (charge : rest.Log → Nat)
    (allowed : admitted a.b.q = true) (fit : representable a.b.q) (data : ¬empty a.b.q)
    (room : minimum a.b.q fit ≤ a.b.q.room) :
    reachesReader a.b.q fit ∧
    ∃ t es, let log := testedLog rest.Log os.profile a.b a.calls ring fit es
      Route engine os.profile a.b
        (gateChildren a ring (varintChildren a (lengthChildren a (readerChildren a rest))))
        log a.initial t ∧ CheckedReader a fit t (readerAnswer a.b fit (bytes a.initial.mem)).status.toBitVec ∧
      ReaderReport (readerModel os) a.b fit (bytes a.initial.mem) a.publicHeader es ∧
      cost (gateCharge (varintCharge (lengthCharge os.profile (readerCharge charge)))) log ≤ 290 + StreamRead.workBound (readerKey os.profile a.b fit) := by
  obtain ⟨reach,u,es,head,h,bound⟩ := throughReader e gate z size image rest charge allowed fit data room
  obtain ⟨t,branch,checked⟩ := checkReader e h
  have work := h.bound
  obtain ⟨_,_,_,effects⟩ := h.memory
  rw [effects.code] at checked
  refine ⟨reach,t,es,head.append (.block branch (statusScope e)),checked,h.reportTrace,?_⟩
  have len : (statusLog a.b).length ≤ 2 := Nat.le_of_ble_eq_true rfl
  dsimp only [testedLog]
  rw [costAppend,costSteps]
  omega

end Quic.StreamFrame.ARM64
