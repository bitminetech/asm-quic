import Proofs.QuicTPReadARM64OutputRun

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



structure Accepted (a : Invocation os) (log : List (Observation Trace)) (t : Arm64.State) : Prop where
  route : Route engine os.profile a.b (readerChildren a) log a.initial t
  first : First engine os.profile a.b (readerChildren a) a.initial t
  unique : ∀ u, First engine os.profile a.b (readerChildren a) a.initial u → t = u
  abi : restores a t
  status : reg t 0 = 0
  kept : ∀ v : Address, untouched os.profile a.b v → bytes t.mem v.toNat = bytes a.initial.mem v.toNat
  result : outcome (view (bytes a.initial.mem) a.b.connection) (view (bytes t.mem) a.b.connection)
    (incomingWire a.b (bytes a.initial.mem)) 0

theorem accept {log : List (Observation Trace)} (e : Loaded l a) (ok : parsed a = some q)
    (r : Route engine os.profile a.b (readerChildren a) log a.initial s)
    (h : LoopAt a s 1108 a.b.stop [] q) :
    ∃ t, Accepted a (log ++ (commitLog os.profile a.b q.token.isSome).map Observation.step) t := by
  obtain ⟨t,path,abi,status,frame,published⟩ := commitRun e (readerChildren a) h
  have full := r.append path
  obtain ⟨first,unique⟩ := full.complete e.geometry.separate deterministic (congrArg some abi.1)
  exact ⟨t,full,first,unique,abi,status,frame.outside,published.correct ok⟩

variable {d : Invocation os} {k : Load os.profile}

theorem acceptedRuns (e : Loaded l a) (f : Loaded k d) (z : DecoderGrant a) (w : DecoderGrant d)
    (g : CIDGrant a) (g' : CIDGrant d) (layout : a.b = d.b)
    (ctx : PublicContext (peerContext a) (peerContext d))
    (pub : PublicWire (peerContext a) (peerContext d)
      (incomingWire a.b (bytes a.initial.mem)) (incomingWire d.b (bytes d.initial.mem)))
    (ok : parsed a = some q) :
    ∃ log t u, Accepted a log t ∧ Accepted d log u ∧
      cost charge log ≤ 240 * (incomingWire a.b (bytes a.initial.mem)).length + 370 := by
  obtain ⟨q',log,x,y,ok',eq,r0,r1,h0,h1,bound⟩ := acceptedPair e f z w g g' layout ctx pub ok
  obtain ⟨t,left⟩ := accept e ok r0 h0
  obtain ⟨u,right⟩ := accept f ok' r1 h1
  have same : q.token.isSome = q'.token.isSome := by
    simpa [erase] using congrArg (fun x : Pending => x.token.isSome) eq
  refine ⟨_,t,u,left,?_,?_⟩
  · rw [same,layout];exact right
  · rw [costAppend,costSteps]
    have := commitBound os.profile a.b q.token.isSome
    omega

end Quic.TPRead.ARM64
