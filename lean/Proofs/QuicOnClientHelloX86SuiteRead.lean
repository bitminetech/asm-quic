import Proofs.QuicOnClientHelloX86SuiteReadGuard

namespace Quic.OnClientHello.X86_64
open X86
open Quic.Baseline Quic.OnClientHello.Registered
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

open Quic.TPRead (Wire)

open Quic.OnEE (word_read)

variable {cur last mask : Address} {xs ys : Wire} {hi lo : UInt8}

def suiteStepLog (p : Profile) (b : Buffers) (cur : Address) (α : Type) :=
  (loopTestLog p b).map Observation.step ++
    (suiteReadGuardLog p b).map Observation.step ++ fieldLog .suite p b cur α

theorem readSuite (e : Loaded l a) (z : DecoderImage a) (rest : Children Cpu)
    (h0 : SuiteAt a s cur last (hi::lo::xs) ys mask 378) {n : Nat}
    (read : Rd16.reference 2 hi lo = some n) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
      (suiteStepLog os.profile a.b cur rest.Log) s t ∧
      SuiteAt a t (cur+2) last xs ys mask 499 ∧
      t.regs.rdx = (BitVec.ofNat 64 n) := by
  obtain ⟨u,first,check⟩ := testSuite e (decodedChildren a rest) h0
  rw [if_neg (List.cons_ne_nil _ _)] at check
  obtain ⟨v,guard,h,start,_⟩ := suiteReadGuard e (decodedChildren a rest) check
  rw [if_neg (by simp)] at h
  obtain ⟨t,run,r⟩ := readField .suite e z rest (xs := xs ++ ys)
    h.exit.frame h.exit.live h.exit.sp h.exit.pc start h.direction h.window.span read
  have change := r.reply.changed
  refine ⟨_,(first.append guard).append run,⟨r.exit h.exit,?_,h.window.moveWord e.geometry change,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,r.next,?_,?_⟩,r.result⟩
  · intro v ok
    exact (change.outside v ok).trans (h.outside v ok)
  · exact (r.kept .rbx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.conn
  · exact (r.kept .r13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.limit
  · exact (r.kept .r14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.work
  · exact (r.kept .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.tls
  · exact (r.kept .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.base
  · rw [change.word 8 (by cases os <;> decide) (by cases os <;> decide)]
    exact h.key
  · rw [change.word 24 (by cases os <;> decide) (by cases os <;> decide)]
    exact h.group
  · rw [change.word 0 (by cases os <;> decide) (by cases os <;> decide)]
    exact h.flags
  · exact (congrArg Prod.fst r.ambient).trans h.direction
  · exact (r.kept .r12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.bound
  · rw [change.word 16 (by cases os <;> decide) (by cases os <;> decide)]
    exact h.savedEnd

theorem oddSuite (e : Loaded l a) (c : Children Cpu)
    (h : SuiteAt a s cur last [hi] ys mask 378) :
    ∃ t, Route engine os.profile a.b c
      ((loopTestLog os.profile a.b).map Observation.step ++ (suiteReadGuardLog os.profile a.b).map Observation.step) s t ∧
      SuiteAt a t cur last [hi] ys mask 2464 := by
  obtain ⟨u,first,check⟩ := testSuite e c h
  rw [if_neg (List.cons_ne_nil _ _)] at check
  obtain ⟨v,guard,done,_,_⟩ := suiteReadGuard e c check
  rw [if_pos (by simp)] at done
  exact ⟨_,first.append guard,done⟩

end Quic.OnClientHello.X86_64
