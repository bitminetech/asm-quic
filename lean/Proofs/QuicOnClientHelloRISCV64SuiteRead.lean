import Proofs.QuicOnClientHelloRISCV64SuiteReadGuard

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)

open Quic.OnEE (word_read)

variable {cur last mask : Address} {xs ys : Wire} {hi lo : UInt8}

def suiteStepLog (b : Buffers) (cur : Address) (α : Type) :=
  (loopTestLog b).map Observation.step ++
    (suiteReadGuardLog b).map Observation.step ++ fieldLog .suite b cur α

theorem readSuite (e : Loaded l a) (z : DecoderImage a) (rest : Children RAMMachine)
    (h0 : SuiteAt l a s cur last (hi::lo::xs) ys mask 224) {n : Nat}
    (read : Rd16.reference 2 hi lo = some n) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
      (suiteStepLog a.b cur rest.Log) s t ∧
      SuiteAt l a t (cur+2) last xs ys mask 284 ∧
      HasWord t 11 (BitVec.ofNat 64 n) := by
  obtain ⟨u,first,check⟩ := testSuite e (decodedChildren a rest) h0
  rw [if_neg (List.cons_ne_nil _ _)] at check
  obtain ⟨v,guard,h,two⟩ := suiteReadGuard e (decodedChildren a rest) check
  rw [if_neg (by simp)] at h
  obtain ⟨t,run,r⟩ := readField .suite e z rest (xs := xs ++ ys)
    h.exit.pc h.exit.sp h.cursor two h.window.span read
  have change := r.reply.changed
  refine ⟨_,(first.append guard).append run,⟨r.exit h.exit,?_,h.window.moveWord e.geometry change,
    ?_,?_,?_,?_,?_,?_,?_,?_,r.next,?_,?_⟩,r.result⟩
  · intro v ok
    exact (change.outside v ok).trans (h.outside v ok)
  · exact r.kept (j := 9) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.conn
  · exact r.kept (j := 20) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.limit
  · exact r.kept (j := 26) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.work
  · exact r.kept (j := 18) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.tls
  · exact r.kept (j := 25) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.base
  · exact r.kept (j := 22) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.key
  · exact r.kept (j := 24) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.group
  · exact r.kept (j := 21) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.flags
  · exact r.kept (j := 19) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.bound
  · exact r.kept (j := 23) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.savedEnd

theorem oddSuite (e : Loaded l a) (c : Children RAMMachine)
    (h : SuiteAt l a s cur last [hi] ys mask 224) :
    ∃ t, Route engine .linuxRV a.b c
      ((loopTestLog a.b).map Observation.step ++ (suiteReadGuardLog a.b).map Observation.step) s t ∧
      SuiteAt l a t cur last [hi] ys mask 1412 := by
  obtain ⟨u,first,check⟩ := testSuite e c h
  rw [if_neg (List.cons_ne_nil _ _)] at check
  obtain ⟨v,guard,done,_⟩ := suiteReadGuard e c check
  rw [if_pos (by simp)] at done
  exact ⟨_,first.append guard,done⟩

end Quic.OnClientHello.RISCV64
