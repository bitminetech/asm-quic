import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64Status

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

variable {fit : representable a.b.q} {code : Address}

theorem finishReadFailure (e : Loaded l a) {c : Children RAMMachine} {pre : List (Observation c.Log)}
    (head : Route engine .linuxRV a.b c pre a.initial s)
    (h : CheckedReader l a fit s code) (reach : reachesReader a.b.q fit) (bad : code ≠ 0) :
    ∃ t, Complete a c (invalidReturn a.b pre) t := by
  have exit := h.exitAt
  rw [if_neg bad] at exit
  obtain ⟨prior,setup,_,effects⟩ := h.memory
  obtain ⟨choice,failed⟩ := effects.failure e.geometry reach setup.bank bad
  obtain ⟨u,stores,ready,status,mem⟩ := invalidExit e c exit
  obtain ⟨t,leave,abi,result,same⟩ := epilogue e ready c status
  have run := (head.append stores).append leave
  have endAt := run.complete e.geometry.separate deterministic (abi.1)
  refine ⟨t,run,endAt.1,endAt.2,abi,?_,?_⟩
  · rw [choice];exact result
  · rw [choice,same,mem]
    exact failed

noncomputable def testedLog (α : Type) (b : Buffers) (calls : Calls .linuxRV)
    (ring : Load .linuxRV) (fit : representable b.q) (es : ReaderLog) :=
  readLog α b calls ring fit es ++ (statusLog b).map Observation.step

theorem throughTest (e : Loaded l a) (gate : GateImage a ring) (z : PutImage a) (size : LengthImage a)
    (image : ReaderImage a) (rest : Children RAMMachine) (charge : rest.Log → Nat)
    (allowed : admitted a.b.q = true) (fit : representable a.b.q) (data : ¬empty a.b.q)
    (room : minimum a.b.q fit ≤ a.b.q.room) :
    reachesReader a.b.q fit ∧
    ∃ t es, let log := testedLog rest.Log a.b a.calls ring fit es
      Route engine .linuxRV a.b
        (gateChildren a ring (varintChildren a z (lengthChildren a (readerChildren a rest))))
        log a.initial t ∧ CheckedReader l a fit t (readerAnswer a.b fit (bytes a a.initial)).status.toBitVec ∧
      ReaderReport readerModel a.b fit (bytes a a.initial) a.publicHeader es ∧
      cost (gateCharge (varintCharge (lengthCharge .linuxRV (readerCharge charge)))) log ≤ 290 + StreamRead.workBound (readerKey .linuxRV a.b fit) := by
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

end Quic.StreamFrame.RISCV64
