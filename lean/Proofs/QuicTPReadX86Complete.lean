import Expected.QuicTPReadResult
import Proofs.QuicTPReadX86Accepted

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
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

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}



abbrev Complete (a : Invocation os) :=
  Completed engine os.profile a.b (readerChildren a) (fun s => bytes s.mem) (restores a)
    (fun s v => s.regs.rax = v) a.initial

theorem AcceptedRun.done {log : List (Observation Trace)} (h : AcceptedRun a log t) :
    Complete a log 0 t :=
  ⟨h.route,h.first,h.unique,h.abi,h.status,h.kept,fun impossible => False.elim (impossible rfl),h.result⟩

theorem Rejected.done {log : List (Observation Trace)}
    (h : Rejected a (cidChildren a (copyChildren a)) log t) :
    Complete a log 8 t :=
  ⟨h.route,h.first,h.unique,h.abi,h.status,fun v hv => h.kept v hv.2,fun _ => h.kept,h.result⟩

variable {d : Invocation os} {k : Load os.profile}

theorem pairedRuns (e : Loaded l a) (f : Loaded k d) (z : DecoderGrant a) (w : DecoderGrant d)
    (g : CIDGrant a) (g' : CIDGrant d) (cp : CopyGrant a) (cp' : CopyGrant d)
    (layout : a.b = d.b)
    (ctx : PublicContext (peerContext a) (peerContext d))
    (pub : PublicWire (peerContext a) (peerContext d)
      (incomingWire a.b (bytes a.initial.mem)) (incomingWire d.b (bytes d.initial.mem)))
    (tx : priorMax a.b (bytes a.initial.mem) = priorMax d.b (bytes d.initial.mem)) :
    ∃ (log : List (Observation Trace)) (status : Nat) (t u : Cpu),
      Complete a log status t ∧ Complete d log status u ∧
      cost charge log ≤ 240 * (incomingWire a.b (bytes a.initial.mem)).length + 512 := by
  cases ok : parsed a with
  | none =>
    obtain ⟨log,t,u,left,right,bound⟩ := rejectedRuns e f z w g g' cp cp' layout ctx pub ok
    exact ⟨log,8,t,u,left.done,right.done,by omega⟩
  | some q =>
    obtain ⟨log,t,u,left,right,bound⟩ := acceptedRuns e f z w g g' cp cp' layout ctx pub tx ok
    exact ⟨log,0,t,u,left.done,right.done,by omega⟩

theorem singleRun (e : Loaded l a) (z : DecoderGrant a) (g : CIDGrant a) (cp : CopyGrant a) :
    ∃ (log : List (Observation Trace)) (status : Nat) (t : Cpu),
      Complete a log status t ∧ cost charge log ≤ 240 * (incomingWire a.b (bytes a.initial.mem)).length + 512 ∧
      (status,state (view (bytes t.mem) a.b.connection)) =
        reference (peerContext a) (state (view (bytes a.initial.mem) a.b.connection))
          (incomingWire a.b (bytes a.initial.mem)) := by
  obtain ⟨log,status,t,_,done,_,bound⟩ := pairedRuns e e z z g g cp cp rfl
    ⟨rfl,rfl,rfl,rfl,rfl⟩ (.refl _ _) rfl
  refine ⟨log,status,t,done,bound,Prod.ext done.exactBytes.1 ?_⟩
  exact (prefix_state done.exactBytes.2).trans (realizes _ _)

end Quic.TPRead.X86_64
