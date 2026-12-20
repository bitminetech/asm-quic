import Proofs.QuicOnEEDelivery
import Proofs.QuicOnEEX86Parse
import Proofs.QuicOnEEX86ReaderExit

namespace Quic.OnEE.X86_64
open X86
open Quic.Baseline Quic.OnEE.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.TPRead (Wire PublicWire PublicContext)
open Quic.TPRead.Registered (context state prefix_state priorMax)

variable {r : ReaderPlan os.profile} {lo : Address} {xs ys : Wire}
  {t u : Cpu} {d : Invocation os} {log : ReaderLog} {n : Nat}

abbrev Complete (a : Invocation os) (r : ReaderPlan os.profile) :=
  Completed engine os.profile a.b (children a r) (fun s => bytes s.mem) (restores a)
    (fun s v => s.regs.rax = v) a.initial

def message (a : Invocation os) := incomingWire a.b (bytes a.initial.mem)

def partLog (p : Profile) (b : Buffers) (wire : Wire) := parseLog p b ReaderLog (selection b.start wire)

def wholeLog (p : Profile) (b : Buffers) (wire : Wire) (log : ReaderLog) : List (Observation HandlerTrace) :=
  partLog p b wire ++ (launchLog p b).map Observation.step ++
    [.nested .params (.inr (.inr log))] ++
    (resumeLog b).map Observation.step ++ (restoreLog p b).map Observation.step

theorem partBound (p : Profile) (b : Buffers) (wire : Wire) :
    cost steps (partLog p b wire) ≤ 100 * wire.length + 500 := by
  rw [charge_eq]
  exact parseCost p b readerCost wire

theorem wholeBound (p : Profile) (b : Buffers) (wire : Wire)
    (bound : readerCost log ≤ 240 * wire.length + 512) :
    cost steps (wholeLog p b wire log) ≤ 340 * wire.length + 1050 := by
  rw [wholeLog,costAppend,costAppend,costAppend,costAppend,costSteps,costSteps,costSteps,readerCharge]
  have c := partBound p b wire
  have l : (launchLog p b).length = 3 := rfl
  have j : (resumeLog b).length = 1 := rfl
  have k : (restoreLog p b).length ≤ 15 := Nat.le_of_ble_eq_true rfl
  omega

theorem closeRejected (e : Loaded l a)
    (run : Route engine os.profile a.b (children a r) (partLog os.profile a.b (message a)) a.initial t)
    (h : Rejected a t n) (choice : parameters (message a) = .error n) :
    Complete a r (partLog os.profile a.b (message a)) n t := by
  have first := run.complete e.geometry.separate deterministic (congrArg some h.abi.1)
  exact ⟨run,first.1,first.2,h.abi,h.status,.rejected e.geometry h.kept choice⟩

theorem closeReader (e : Loaded l a)
    (run : Route engine os.profile a.b (children a r)
      (partLog os.profile a.b (message a) ++ (launchLog os.profile a.b).map Observation.step) a.initial s)
    (h : Calling a r s lo xs) (done : ReadDone a r s lo xs log n t)
    (choice : parameters (message a) = .ok xs) :
    ∃ v, Complete a r (wholeLog os.profile a.b (message a) log) n v := by
  obtain ⟨w,back,ready,status,same⟩ := resumeReader e h done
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

end Quic.OnEE.X86_64
