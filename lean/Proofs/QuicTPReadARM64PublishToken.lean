import Expected.QuicTPReadResult
import Proofs.QuicTPReadARM64Publication

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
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

open Quic.Vget (relativeAddress)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}



abbrev Complete (a : Invocation os) :=
  Completed engine os.profile a.b (readerChildren a) (fun s => bytes s.mem) (restores a)
    (fun s v => reg s 0 = v) a.initial

theorem Accepted.done {log : List (Observation Trace)} (h : Accepted a log t) :
    Complete a log 0 t :=
  ⟨h.route,h.first,h.unique,h.abi,h.status,h.kept,fun impossible => False.elim (impossible rfl),h.result⟩

theorem Rejected.done {log : List (Observation Trace)}
    (h : Rejected a (cidChildren a (copyChildren a)) log t) :
    Complete a log 8 t :=
  ⟨h.route,h.first,h.unique,h.abi,h.status,fun v hv => h.kept v hv.2,fun _ => h.kept,h.result⟩

variable {d : Invocation os} {k : Load os.profile}

theorem pairedRuns (e : Loaded l a) (f : Loaded k d) (z : DecoderGrant a) (w : DecoderGrant d)
    (g : CIDGrant a) (g' : CIDGrant d) (layout : a.b = d.b)
    (ctx : PublicContext (peerContext a) (peerContext d))
    (pub : PublicWire (peerContext a) (peerContext d)
      (incomingWire a.b (bytes a.initial.mem)) (incomingWire d.b (bytes d.initial.mem))) :
    ∃ (log : List (Observation Trace)) (status : Nat) (t u : Arm64.State),
      Complete a log status t ∧ Complete d log status u ∧
      cost charge log ≤ 240 * (incomingWire a.b (bytes a.initial.mem)).length + 512 := by
  cases ok : parsed a with
  | none =>
    obtain ⟨log,t,u,left,right,bound⟩ := rejectedRuns e f z w g g' layout ctx pub ok
    exact ⟨log,8,t,u,left.done,right.done,by omega⟩
  | some q =>
    obtain ⟨log,t,u,left,right,bound⟩ := acceptedRuns e f z w g g' layout ctx pub ok
    exact ⟨log,0,t,u,left.done,right.done,by omega⟩

end Quic.TPRead.ARM64
