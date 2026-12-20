import Proofs.QuicOnEEDelivery
import Proofs.QuicOnEERISCV64Parse
import Proofs.QuicOnEERISCV64ReaderExit

noncomputable section
namespace Quic.OnEE.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnEE.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire PublicWire PublicContext)
open Quic.TPRead.Registered (context state prefix_state priorMax)

variable {r : ReaderPlan .linuxRV} {lo : Address} {xs ys : Wire}
  {t u : RAMMachine} {d : Invocation} {log : ReaderLog} {n : Nat}

abbrev Complete (a : Invocation) (r : ReaderPlan .linuxRV) :=
  Completed engine .linuxRV a.b (children a r) (bytes a) (restores a)
    (fun s v => HasWord s 10 v) a.initial

def message (a : Invocation) := incomingWire a.b (bytes a a.initial)

def partLog (b : Buffers) (wire : Wire) := parseLog b ReaderLog (selection b.start wire)

def wholeLog (b : Buffers) (wire : Wire) (log : ReaderLog) : List (Observation HandlerTrace) :=
  partLog b wire ++ (launchLog b).map Observation.step ++
    [.nested .params (.inr (.inr log))] ++
    (resumeLog b).map Observation.step ++ (restoreLog b).map Observation.step

theorem partBound (b : Buffers) (wire : Wire) :
    cost steps (partLog b wire) ≤ 100 * wire.length + 500 := by
  rw [charge_eq]
  exact parseCost b readerCost wire

theorem wholeBound (b : Buffers) (wire : Wire)
    (bound : readerCost log ≤ 240 * wire.length + 512) :
    cost steps (wholeLog b wire log) ≤ 340 * wire.length + 1050 := by
  rw [wholeLog,costAppend,costAppend,costAppend,costAppend,costSteps,costSteps,costSteps,readerCharge]
  have c := partBound b wire
  have l : (launchLog b).length = 3 := rfl
  have j : (resumeLog b).length = 1 := rfl
  have k : (restoreLog b).length ≤ 15 := Nat.le_of_ble_eq_true rfl
  omega

theorem closeRejected (e : Loaded l a)
    (run : Route engine .linuxRV a.b (children a r) (partLog a.b (message a)) a.initial t)
    (h : Rejected a t n) (choice : parameters (message a) = .error n) :
    Complete a r (partLog a.b (message a)) n t := by
  have first := run.complete e.geometry.separate deterministic h.abi.1
  exact ⟨run,first.1,first.2,h.abi,h.status,.rejected e.geometry h.kept choice⟩

theorem closeReader (e : Loaded l a)
    (run : Route engine .linuxRV a.b (children a r)
      (partLog a.b (message a) ++ (launchLog a.b).map Observation.step) a.initial s)
    (h : Calling a r s lo xs) (done : ReadDone a r s lo xs log n t)
    (choice : parameters (message a) = .ok xs) :
    ∃ v, Complete a r (wholeLog a.b (message a) log) n v := by
  obtain ⟨w,back,ready,status,same⟩ := resumeReader e h done
  obtain ⟨v,finish,abi,code,mem⟩ := epilogue e ready (children a r) status
  have route := ((run.append (h.route done)).append back).append finish
  have first := route.complete e.geometry.separate deterministic abi.1
  refine ⟨v,route,first.1,first.2,abi,code,?_⟩
  change Delivery .linuxRV a.b (bytes a a.initial) (bytes a v) n
  rw [mem,same]
  apply Delivery.reader (r := r) (lo := lo) e.geometry h.outside choice _ done.kept done.rollback
  have exactResult := done.exactBytes
  change TPRead.Registered.outcome (view (bytes a s) a.b.connection)
    (view (bytes a t) a.b.connection)
    (TPRead.Registered.incomingWire (r.buffers a.b lo (endOf lo xs)) (bytes a s)) n at exactResult
  rw [h.payload] at exactResult
  exact exactResult

end Quic.OnEE.RISCV64
