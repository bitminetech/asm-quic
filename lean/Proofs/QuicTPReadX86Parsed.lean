import Proofs.QuicTPReadX86Decision
import Proofs.QuicTPReadX86IdentityRuns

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

variable {d : Invocation os} {k : Load os.profile}

def parsed (a : Invocation os) :=
  let w := incomingWire a.b (bytes a.initial.mem)
  parse (peerContext a) (w.length / 2) {} w

theorem rejectedRuns (e : Loaded l a) (f : Loaded k d) (z : DecoderGrant a) (w : DecoderGrant d)
    (g : CIDGrant a) (g' : CIDGrant d) (cp : CopyGrant a) (cp' : CopyGrant d) (layout : a.b = d.b)
    (ctx : PublicContext (peerContext a) (peerContext d))
    (pub : PublicWire (peerContext a) (peerContext d) (incomingWire a.b (bytes a.initial.mem)) (incomingWire d.b (bytes d.initial.mem)))
    (bad : parsed a = none) :
    ∃ log t u, Rejected a (cidChildren a (copyChildren a)) log t ∧ Rejected d (cidChildren d (copyChildren d)) log u ∧
      cost charge log ≤
        240 * (incomingWire a.b (bytes a.initial.mem)).length + 352 := by
  let ca := decodedChildren a (cidChildren a (copyChildren a))
  let cd := decodedChildren d (cidChildren d (copyChildren d))
  obtain ⟨x,p₀,l₀⟩ := loopStart e ca
  obtain ⟨y,q₀,r₀⟩ := loopStart f cd
  have start : d.b.start = a.b.start := by rw [layout]
  rw [start] at r₀
  obtain ⟨log,u,v,p₁,q₁,l₁,r₁,bound⟩ := parseLoop e f z w g g' cp cp' layout ctx pub rfl l₀ r₀
  have eq : (parsed a).map erase = (parsed d).map erase :=
    (public_step (p := {}) (q := {}) ctx rfl pub).1
  rw [bad,Option.map_none,eq_comm,Option.map_eq_none_iff] at eq
  change CheckedAt a u (parsed a) at l₁
  change CheckedAt d v (parsed d) at r₁
  rw [bad] at l₁
  rw [eq] at r₁
  obtain ⟨_,_,_,l₂⟩ := l₁
  obtain ⟨_,_,_,r₂⟩ := r₁
  have bad' := eq
  unfold parsed peerContext at bad bad'
  obtain ⟨t,p₃,abi,status,kept,eq⟩ := failure e ca l₂
  obtain ⟨t',q₃,abi',status',kept',eq'⟩ := failure f cd r₂
  have left : Route engine os.profile a.b ca (malformedLog os.profile a.b log) a.initial t :=
    (p₀.append p₁).append p₃
  have right : Route engine os.profile d.b cd (malformedLog os.profile d.b log) d.initial t' :=
    (q₀.append q₁).append q₃
  obtain ⟨first,unique⟩ := left.complete e.geometry.separate deterministic (congrArg some abi.1)
  obtain ⟨first',unique'⟩ := right.complete f.geometry.separate deterministic (congrArg some abi'.1)
  refine ⟨malformedLog os.profile a.b log,t,t',
    ⟨left,first,unique,abi,status,kept,by rw [outcome,reference,after,bad];exact ⟨rfl,eq⟩⟩,
    ⟨?_,first',unique',abi',status',kept',by rw [outcome,reference,after,bad'];exact ⟨rfl,eq'⟩⟩,?_⟩
  · rw [layout];exact right
  · apply Nat.le_trans (malformedCost charge os.profile a.b log)
    omega

theorem acceptedPair (e : Loaded l a) (f : Loaded k d) (z : DecoderGrant a) (w : DecoderGrant d)
    (g : CIDGrant a) (g' : CIDGrant d) (cp : CopyGrant a) (cp' : CopyGrant d) (layout : a.b = d.b)
    (ctx : PublicContext (peerContext a) (peerContext d))
    (pub : PublicWire (peerContext a) (peerContext d) (incomingWire a.b (bytes a.initial.mem)) (incomingWire d.b (bytes d.initial.mem)))
    (ok : parsed a = some q) :
    ∃ (q' : Pending) (log : List (Observation Trace)) (u v : Cpu),
      parsed d = some q' ∧ erase q = erase q' ∧
      Route engine os.profile a.b (readerChildren a) log a.initial u ∧
      Route engine os.profile d.b (readerChildren d) log d.initial v ∧
      LoopAt a u 1365 a.b.stop [] q ∧ LoopAt d v 1365 d.b.stop [] q' ∧
      cost charge log ≤ 240 * (incomingWire a.b (bytes a.initial.mem)).length + 352 := by
  let ca := decodedChildren a (cidChildren a (copyChildren a))
  let cd := decodedChildren d (cidChildren d (copyChildren d))
  obtain ⟨x,p₀,l₀⟩ := loopStart e ca
  obtain ⟨y,q₀,r₀⟩ := loopStart f cd
  have start : d.b.start = a.b.start := by rw [layout]
  rw [start] at r₀
  obtain ⟨log,u,v,p₁,q₁,l₁,r₁,bound⟩ := parseLoop e f z w g g' cp cp' layout ctx pub rfl l₀ r₀
  have eq : (parsed a).map erase = (parsed d).map erase :=
    (public_step (p := {}) (q := {}) ctx rfl pub).1
  change CheckedAt a u (parsed a) at l₁
  change CheckedAt d v (parsed d) at r₁
  rw [ok] at eq l₁
  cases second : parsed d with
  | none => simp [second] at eq
  | some q' =>
    rw [second] at r₁
    simp only [second,Option.map_some,Option.some.injEq] at eq
    refine ⟨q',_,u,v,rfl,eq,p₀.append p₁,?_,l₁,r₁,?_⟩
    · have logs : firstEvent a.b = firstEvent d.b ∧ initLog os.profile a.b = initLog os.profile d.b :=
        by rw [layout];exact ⟨rfl,rfl⟩
      rw [logs.1,logs.2]
      exact q₀.append q₁
    · let front : List (Observation Trace) :=
        .step (firstEvent a.b) :: (initLog os.profile a.b).map Observation.step
      change cost charge (front ++ log) ≤ _
      rw [costAppend]
      have n : cost charge front ≤ 48 := by
        change cost charge ((firstEvent a.b :: initLog os.profile a.b).map Observation.step) ≤ 48
        rw [costSteps];exact of_decide_eq_true rfl
      exact Nat.le_trans (Nat.add_le_add n bound) (by omega)

end Quic.TPRead.X86_64
