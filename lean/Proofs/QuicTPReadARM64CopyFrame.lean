import Proofs.QuicTPReadARM64CopyRun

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

variable {d : Invocation os} {k : Load os.profile}

theorem acceptedPair (e : Loaded l a) (f : Loaded k d) (z : DecoderGrant a) (w : DecoderGrant d)
    (g : CIDGrant a) (g' : CIDGrant d) (layout : a.b = d.b)
    (ctx : PublicContext (peerContext a) (peerContext d))
    (pub : PublicWire (peerContext a) (peerContext d) (incomingWire a.b (bytes a.initial.mem)) (incomingWire d.b (bytes d.initial.mem)))
    (ok : parsed a = some q) :
    ∃ (q' : Pending) (log : List (Observation Trace)) (u v : Arm64.State),
      parsed d = some q' ∧ erase q = erase q' ∧
      Route engine os.profile a.b (readerChildren a) log a.initial u ∧
      Route engine os.profile d.b (readerChildren d) log d.initial v ∧
      LoopAt a u 1108 a.b.stop [] q ∧ LoopAt d v 1108 d.b.stop [] q' ∧
      cost charge log ≤ 240 * (incomingWire a.b (bytes a.initial.mem)).length + 330 := by
  let ca := decodedChildren a (cidChildren a (copyChildren a))
  let cd := decodedChildren d (cidChildren d (copyChildren d))
  obtain ⟨x,p₀,l₀⟩ := loopStart e ca
  obtain ⟨y,q₀,r₀⟩ := loopStart f cd
  have start : d.b.start = a.b.start := by rw [layout]
  rw [start] at r₀
  obtain ⟨log,u,v,p₁,q₁,l₁,r₁,bound⟩ := parseLoop e f z w g g' layout ctx pub rfl l₀ r₀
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
      have n : cost charge front = 23 := costSteps charge (firstEvent a.b :: initLog os.profile a.b)
      rw [n]
      omega

end Quic.TPRead.ARM64
