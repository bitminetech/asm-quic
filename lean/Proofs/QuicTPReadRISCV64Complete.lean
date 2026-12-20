import Expected.QuicTPReadResult
import Proofs.QuicTPReadRISCV64Accepted

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}



abbrev Complete (a : Invocation) :=
  Completed engine .linuxRV a.b (readerChildren a) (bytes a) (restores a)
    (fun s v => s.regs.get? .x10 = some v) a.initial

theorem AcceptedRun.done {log : List (Observation Trace)} (h : AcceptedRun a log t) :
    Complete a log 0 t :=
  ⟨h.route,h.first,h.unique,h.abi,h.status,h.kept,fun impossible => False.elim (impossible rfl),h.result⟩

theorem Rejected.done {log : List (Observation Trace)}
    (h : Rejected a (cidChildren a (copyChildren a)) log t) :
    Complete a log 8 t :=
  ⟨h.route,h.first,h.unique,h.abi,h.status,fun v hv => h.kept v hv.2,fun _ => h.kept,h.result⟩

variable {d : Invocation} {k : Load .linuxRV}

theorem pairedRuns (e : Loaded l a) (f : Loaded k d) (z : DecoderGrant a) (w : DecoderGrant d)
    (g : CIDGrant a) (g' : CIDGrant d) (cp : CopyGrant a) (cp' : CopyGrant d)
    (layout : a.b = d.b)
    (ctx : PublicContext (peerContext a) (peerContext d))
    (pub : PublicWire (peerContext a) (peerContext d)
      (incomingWire a.b (bytes a a.initial)) (incomingWire d.b (bytes d d.initial)))
    (tx : priorMax a.b (bytes a a.initial) = priorMax d.b (bytes d d.initial)) :
    ∃ (log : List (Observation Trace)) (status : Nat) (t u : RAMMachine),
      Complete a log status t ∧ Complete d log status u ∧
      cost charge log ≤ 240 * (incomingWire a.b (bytes a a.initial)).length + 512 := by
  cases ok : parsed a with
  | none =>
    obtain ⟨log,t,u,left,right,bound⟩ := rejectedRuns e f z w g g' cp cp' layout ctx pub ok
    exact ⟨log,8,t,u,left.done,right.done,by omega⟩
  | some q =>
    obtain ⟨log,t,u,left,right,bound⟩ := acceptedRuns e f z w g g' cp cp' layout ctx pub tx ok
    exact ⟨log,0,t,u,left.done,right.done,by omega⟩

theorem singleRun (e : Loaded l a) (z : DecoderGrant a) (g : CIDGrant a) (cp : CopyGrant a) :
    ∃ (log : List (Observation Trace)) (status : Nat) (t : RAMMachine),
      Complete a log status t ∧ cost charge log ≤ 240 * (incomingWire a.b (bytes a a.initial)).length + 512 ∧
      (status,state (view (bytes a t) a.b.connection)) =
        reference (peerContext a) (state (view (bytes a a.initial) a.b.connection))
          (incomingWire a.b (bytes a a.initial)) := by
  obtain ⟨log,status,t,_,done,_,bound⟩ := pairedRuns e e z z g g cp cp rfl
    ⟨rfl,rfl,rfl,rfl,rfl⟩ (.refl _ _) rfl
  refine ⟨log,status,t,done,bound,Prod.ext done.exactBytes.1 ?_⟩
  exact (prefix_state done.exactBytes.2).trans (realizes _ _)

end Quic.TPRead.RISCV64
