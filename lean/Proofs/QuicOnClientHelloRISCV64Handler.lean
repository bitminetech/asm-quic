import Proofs.QuicOnClientHelloDelivery
import Proofs.QuicOnClientHelloRISCV64Prepare
import Proofs.QuicOnClientHelloRISCV64AfterReader

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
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

variable {pre : List (Observation HandlerTrace)} {sel : Selection}

def wholeLog (b : Buffers) (start : List (Observation HandlerTrace)) (log : ReaderLog) (n : Nat) :
    List (Observation HandlerTrace) :=
  start ++ (launchLog b).map Observation.step ++
    [.nested .params (.inr (.inr (.inr (.inr log))))] ++
    (resumeLog b (BitVec.ofNat 64 n)).map Observation.step ++ (restoreLog b).map Observation.step

theorem wholeBound (b : Buffers) (size : Nat)
    (front : cost steps pre ≤ 136 * size + 874)
    (bound : readerCost log ≤ 240 * size + 512) :
    cost steps (wholeLog b pre log n) ≤ 376 * size + 1412 := by
  rw [wholeLog,costAppend,costAppend,costAppend,costAppend,costSteps,costSteps,costSteps,readerCharge]
  have l : (launchLog b).length ≤ 3 := Nat.le_of_ble_eq_true rfl
  have j := resumeBound b (BitVec.ofNat 64 n)
  have k : (restoreLog b).length ≤ 16 := Nat.le_of_ble_eq_true rfl
  omega

theorem closeRejected (e : Loaded l a)
    (run : Route engine .linuxRV a.b (children a r) pre a.initial t)
    (h : Rejected a t n) (choice : prepare (retry a) (message a) = .error n) :
    Complete a r pre n t := by
  have first := run.complete e.geometry.separate deterministic h.abi.1
  exact ⟨run,first.1,first.2,h.abi,h.status,.rejected e.geometry h.kept choice⟩

theorem closeReader (e : Loaded l a)
    (run : Route engine .linuxRV a.b (children a r)
      (pre ++ (launchLog a.b).map Observation.step) a.initial s)
    (h : Calling a r s lo xs) (carry : Carried a s sel) (done : ReadDone a r s lo xs log n t)
    (choice : prepare (retry a) (message a) = .ok (sel,xs)) :
    ∃ v, Complete a r (wholeLog a.b pre log n) n v := by
  obtain ⟨exitAt,held,ret⟩ := resumeReader e h carry done
  obtain ⟨w,back,ready,status,same⟩ := afterReader e (children a r) exitAt held ret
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

end Quic.OnClientHello.RISCV64
