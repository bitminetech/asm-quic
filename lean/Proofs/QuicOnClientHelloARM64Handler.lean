import Proofs.QuicOnClientHelloDelivery
import Proofs.QuicOnClientHelloARM64Prepare
import Proofs.QuicOnClientHelloARM64AfterReader

namespace Quic.OnClientHello.ARM64
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.TPRead (Wire PublicWire PublicContext)
open Quic.TPRead.Registered (context state prefix_state priorMax)

variable {r : ReaderPlan os.profile} {lo : Address} {xs ys : Wire}
  {t u : Arm64.State} {d : Invocation os} {log : ReaderLog} {n : Nat}

abbrev Complete (a : Invocation os) (r : ReaderPlan os.profile) :=
  Completed engine os.profile a.b (children a r) (fun s => bytes s.mem) (restores a)
    (fun s v => reg s 0 = v) a.initial

variable {pre : List (Observation HandlerTrace)} {sel : Selection}

def wholeLog (p : Profile) (b : Buffers) (start : List (Observation HandlerTrace)) (log : ReaderLog) (n : Nat) :
    List (Observation HandlerTrace) :=
  start ++ (launchLog p b).map Observation.step ++
    [.nested .params (.inr (.inr (.inr (.inr log))))] ++
    (resumeLog b (BitVec.ofNat 64 n)).map Observation.step ++ (restoreLog p b).map Observation.step

theorem wholeBound (p : Profile) (b : Buffers) (size : Nat)
    (front : cost steps pre ≤ 136 * size + 874)
    (bound : readerCost log ≤ 240 * size + 512) :
    cost steps (wholeLog p b pre log n) ≤ 376 * size + 1412 := by
  rw [wholeLog,costAppend,costAppend,costAppend,costAppend,costSteps,costSteps,costSteps,readerCharge]
  have l : (launchLog p b).length ≤ 3 := Nat.le_of_ble_eq_true rfl
  have j := resumeBound b (BitVec.ofNat 64 n)
  have k : (restoreLog p b).length ≤ 16 := Nat.le_of_ble_eq_true rfl
  omega

theorem closeRejected (e : Loaded l a)
    (run : Route engine os.profile a.b (children a r) pre a.initial t)
    (h : Rejected a t n) (choice : prepare (retry a) (message a) = .error n) :
    Complete a r pre n t := by
  have first := run.complete e.geometry.separate deterministic (congrArg some h.abi.1)
  exact ⟨run,first.1,first.2,h.abi,h.status,.rejected e.geometry h.kept choice⟩

theorem closeReader (e : Loaded l a)
    (run : Route engine os.profile a.b (children a r)
      (pre ++ (launchLog os.profile a.b).map Observation.step) a.initial s)
    (h : Calling a r s lo xs) (carry : Carried a s sel) (done : ReadDone a r s lo xs log n t)
    (choice : prepare (retry a) (message a) = .ok (sel,xs)) :
    ∃ v, Complete a r (wholeLog os.profile a.b pre log n) n v := by
  obtain ⟨exitAt,held,ret⟩ := resumeReader e h carry done
  obtain ⟨w,back,ready,status,same⟩ := afterReader e (children a r) exitAt held ret
  obtain ⟨v,finish,abi,code,mem⟩ := epilogue e ready (children a r) status
  have route := ((run.append (h.route done)).append back).append finish
  have first := route.complete e.geometry.separate deterministic (congrArg some abi.1)
  refine ⟨v,route,first.1,first.2,abi,code,?_⟩
  change Delivery os.profile a.b (bytes a.initial.mem) (bytes v.mem) n
  rw [mem,same]
  apply Delivery.reader (r := r) (lo := lo) e.geometry h.outside choice _ done.kept done.rollback
  have exactResult := done.exactBytes
  change TPRead.Registered.outcome (view (bytes s.mem) a.b.connection)
    (view (bytes t.mem) a.b.connection)
    (TPRead.Registered.incomingWire (r.buffers a.b lo (endOf lo xs)) (bytes s.mem)) n at exactResult
  rw [h.payload] at exactResult
  exact exactResult

end Quic.OnClientHello.ARM64
