import Proofs.QuicTPReadRISCV64Success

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



def commitLog (b : Buffers) (present full : Bool) :=
  publishLog b ++ publishTokenLog b present ++ txLog b full ++ finishLog b

theorem commitBound (b : Buffers) (present full : Bool) :
    (commitLog b present full).length ≤ 60 := by
  cases present <;> cases full <;> exact Nat.le_of_ble_eq_true rfl

theorem commitRun (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 928 a.b.stop [] q) :
    ∃ t, Route engine .linuxRV a.b c
      ((commitLog a.b q.token.isSome
        (decide (q.limits.maxData ≤ priorMax a.b (bytes a a.initial)))).map Observation.step) s t ∧
      restores a t ∧ HasWord t 10 0 ∧
      (∀ v : Address, untouched .linuxRV a.b v → bytes a t v.toNat = bytes a a.initial v.toNat) ∧
      Published a.b (bytes a a.initial) (bytes a t) q := by
  obtain ⟨_,r0,h0⟩ := publishLimits e c h
  obtain ⟨_,r1,h1,before⟩ := publishToken e c h0
  obtain ⟨u,r2,h2,result⟩ := transmit e c h1 before
  obtain ⟨t,r3,abi,zero,same⟩ := success e c h2
  refine ⟨t,?_,abi,zero,?_,?_⟩
  · simp only [commitLog,List.map_append]
    exact ((r0.append r1).append r2).append r3
  · rw [same];exact h2.outside
  · rw [same];exact result

structure AcceptedRun (a : Invocation) (log : List (Observation Trace)) (t : RAMMachine) : Prop where
  route : Route engine .linuxRV a.b (readerChildren a) log a.initial t
  first : First engine .linuxRV a.b (readerChildren a) a.initial t
  unique : ∀ u, First engine .linuxRV a.b (readerChildren a) a.initial u → t = u
  abi : restores a t
  status : HasWord t 10 0
  kept : ∀ v : Address, untouched .linuxRV a.b v → bytes a t v.toNat = bytes a a.initial v.toNat
  result : outcome (view (bytes a a.initial) a.b.connection) (view (bytes a t) a.b.connection)
    (incomingWire a.b (bytes a a.initial)) 0

theorem accept {log : List (Observation Trace)} (e : Loaded l a) (ok : parsed a = some q)
    (r : Route engine .linuxRV a.b (readerChildren a) log a.initial s)
    (h : LoopAt l a s 928 a.b.stop [] q) :
    ∃ t, AcceptedRun a (log ++ (commitLog a.b q.token.isSome (decide (q.limits.maxData ≤ priorMax a.b (bytes a a.initial)))).map Observation.step) t := by
  obtain ⟨t,path,abi,status,frame,published⟩ := commitRun e (readerChildren a) h
  have full := r.append path
  obtain ⟨first,unique⟩ := full.complete e.geometry.separate deterministic abi.1
  exact ⟨t,full,first,unique,abi,status,frame,published.correct ok⟩

variable {d : Invocation} {k : Load .linuxRV}

theorem acceptedRuns (e : Loaded l a) (f : Loaded k d) (z : DecoderGrant a) (w : DecoderGrant d)
    (g : CIDGrant a) (g' : CIDGrant d) (cp : CopyGrant a) (cp' : CopyGrant d)
    (layout : a.b = d.b)
    (ctx : PublicContext (peerContext a) (peerContext d))
    (pub : PublicWire (peerContext a) (peerContext d)
      (incomingWire a.b (bytes a a.initial)) (incomingWire d.b (bytes d d.initial)))
    (tx : priorMax a.b (bytes a a.initial) = priorMax d.b (bytes d d.initial))
    (ok : parsed a = some q) :
    ∃ log t u, AcceptedRun a log t ∧ AcceptedRun d log u ∧
      cost charge log ≤ 240 * (incomingWire a.b (bytes a a.initial)).length + 412 := by
  obtain ⟨q',log,x,y,ok',eq,r0,r1,h0,h1,bound⟩ := acceptedPair e f z w g g' cp cp' layout ctx pub ok
  obtain ⟨t,left⟩ := accept e ok r0 h0
  obtain ⟨u,right⟩ := accept f ok' r1 h1
  have same : q.token.isSome = q'.token.isSome := by
    simpa [erase] using congrArg (fun x : Pending => x.token.isSome) eq
  have limit : q.limits.maxData = q'.limits.maxData := by
    have projected := congrArg (fun x : Pending => x.limits.maxData) eq
    exact projected
  refine ⟨_,t,u,left,?_,?_⟩
  · rw [same,limit,tx,layout];exact right
  · rw [costAppend,costSteps]
    have := commitBound a.b q.token.isSome (decide (q.limits.maxData ≤ priorMax a.b (bytes a a.initial)))
    omega

end Quic.TPRead.RISCV64
