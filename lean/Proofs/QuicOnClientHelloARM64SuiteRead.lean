import Proofs.QuicOnClientHelloARM64SuiteReadGuard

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

open Quic.TPRead (Wire)

open Quic.OnEE (word_read)

variable {cur last mask : Address} {xs ys : Wire} {hi lo : UInt8}

def suiteStepLog (p : Profile) (b : Buffers) (cur : Address) (α : Type) :=
  (loopTestLog b).map Observation.step ++
    (suiteReadGuardLog b).map Observation.step ++ fieldLog .suite p b cur α

theorem readSuite (e : Loaded l a) (z : DecoderImage a) (rest : Children Arm64.State)
    (h0 : SuiteAt a s cur last (hi::lo::xs) ys mask 312) {n : Nat}
    (read : Rd16.reference 2 hi lo = some n) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
      (suiteStepLog os.profile a.b cur rest.Log) s t ∧
      SuiteAt a t (cur+2) last xs ys mask 400 ∧
      reg t 1 = (BitVec.ofNat 64 n) := by
  obtain ⟨u,first,check⟩ := testSuite e (decodedChildren a rest) h0
  rw [if_neg (List.cons_ne_nil _ _)] at check
  obtain ⟨v,guard,h⟩ := suiteReadGuard e (decodedChildren a rest) check
  rw [if_neg (by simp)] at h
  obtain ⟨t,run,r⟩ := readField .suite e z rest (xs := xs ++ ys)
    h.exit.frame h.exit.live h.exit.sp h.exit.pc h.cursor h.window.span read
  have change := r.reply.changed
  refine ⟨_,(first.append guard).append run,⟨r.exit h.exit,?_,h.window.moveWord e.geometry change,
    ?_,?_,?_,?_,?_,?_,?_,?_,r.next,?_,?_⟩,r.result⟩
  · intro v ok
    exact (change.outside v ok).trans (h.outside v ok)
  · exact (r.kept 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.conn
  · exact (r.kept 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.limit
  · exact (r.kept 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.work
  · exact (r.kept 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.tls
  · exact (r.kept 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.base
  · exact (r.kept 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.key
  · exact (r.kept 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.group
  · exact (r.kept 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.flags
  · exact (r.kept 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.bound
  · exact (r.kept 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.savedEnd

theorem oddSuite (e : Loaded l a) (c : Children Arm64.State)
    (h : SuiteAt a s cur last [hi] ys mask 312) :
    ∃ t, Route engine os.profile a.b c
      ((loopTestLog a.b).map Observation.step ++ (suiteReadGuardLog a.b).map Observation.step) s t ∧
      SuiteAt a t cur last [hi] ys mask 1972 := by
  obtain ⟨u,first,check⟩ := testSuite e c h
  rw [if_neg (List.cons_ne_nil _ _)] at check
  obtain ⟨v,guard,done⟩ := suiteReadGuard e c check
  rw [if_pos (by simp)] at done
  exact ⟨_,first.append guard,done⟩

end Quic.OnClientHello.ARM64
