import Proofs.QuicTPReadX86Success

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



def commitLog (p : Profile) (b : Buffers) (present full : Bool) :=
  publishLog p b ++ publishTokenLog p b present ++ txLog b full ++ finishLog p b

theorem commitBound (p : Profile) (b : Buffers) (present full : Bool) :
    (commitLog p b present full).length ≤ 128 := by
  cases present <;> cases full <;> exact Nat.le_of_ble_eq_true rfl

theorem commitRun (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s 1365 a.b.stop [] q) :
    ∃ t, Route engine os.profile a.b c
      ((commitLog os.profile a.b q.token.isSome
        (decide (q.limits.maxData ≤ priorMax a.b (bytes a.initial.mem)))).map Observation.step) s t ∧
      restores a t ∧ t.regs.rax = 0 ∧
      (∀ v : Address, untouched os.profile a.b v → bytes t.mem v.toNat = bytes a.initial.mem v.toNat) ∧
      Published a.b (bytes a.initial.mem) (bytes t.mem) q := by
  obtain ⟨_,r0,h0,src,m0⟩ := publishLimits e c h
  obtain ⟨_,r1,h1,before⟩ := publishToken e c h0 src m0
  obtain ⟨u,r2,h2,result⟩ := transmit e c h1 before
  obtain ⟨t,r3,abi,zero,same⟩ := success e c h2
  refine ⟨t,?_,abi,zero,?_,?_⟩
  · simp only [commitLog,List.map_append]
    exact ((r0.append r1).append r2).append r3
  · rw [same];exact h2.frame.outside
  · rw [same];exact result

structure AcceptedRun (a : Invocation os) (log : List (Observation Trace)) (t : Cpu) : Prop where
  route : Route engine os.profile a.b (readerChildren a) log a.initial t
  first : First engine os.profile a.b (readerChildren a) a.initial t
  unique : ∀ u, First engine os.profile a.b (readerChildren a) a.initial u → t = u
  abi : restores a t
  status : t.regs.rax = 0
  kept : ∀ v : Address, untouched os.profile a.b v → bytes t.mem v.toNat = bytes a.initial.mem v.toNat
  result : outcome (view (bytes a.initial.mem) a.b.connection) (view (bytes t.mem) a.b.connection)
    (incomingWire a.b (bytes a.initial.mem)) 0

theorem accept {log : List (Observation Trace)} (e : Loaded l a) (ok : parsed a = some q)
    (r : Route engine os.profile a.b (readerChildren a) log a.initial s)
    (h : LoopAt a s 1365 a.b.stop [] q) :
    ∃ t, AcceptedRun a (log ++ (commitLog os.profile a.b q.token.isSome (decide (q.limits.maxData ≤ priorMax a.b (bytes a.initial.mem)))).map Observation.step) t := by
  obtain ⟨t,path,abi,status,frame,published⟩ := commitRun e (readerChildren a) h
  have full := r.append path
  obtain ⟨first,unique⟩ := full.complete e.geometry.separate deterministic (congrArg some abi.1)
  exact ⟨t,full,first,unique,abi,status,frame,published.correct ok⟩

variable {d : Invocation os} {k : Load os.profile}

theorem acceptedRuns (e : Loaded l a) (f : Loaded k d) (z : DecoderGrant a) (w : DecoderGrant d)
    (g : CIDGrant a) (g' : CIDGrant d) (cp : CopyGrant a) (cp' : CopyGrant d)
    (layout : a.b = d.b)
    (ctx : PublicContext (peerContext a) (peerContext d))
    (pub : PublicWire (peerContext a) (peerContext d)
      (incomingWire a.b (bytes a.initial.mem)) (incomingWire d.b (bytes d.initial.mem)))
    (tx : priorMax a.b (bytes a.initial.mem) = priorMax d.b (bytes d.initial.mem))
    (ok : parsed a = some q) :
    ∃ log t u, AcceptedRun a log t ∧ AcceptedRun d log u ∧
      cost charge log ≤ 240 * (incomingWire a.b (bytes a.initial.mem)).length + 480 := by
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
    have := commitBound os.profile a.b q.token.isSome (decide (q.limits.maxData ≤ priorMax a.b (bytes a.initial.mem)))
    omega

end Quic.TPRead.X86_64
