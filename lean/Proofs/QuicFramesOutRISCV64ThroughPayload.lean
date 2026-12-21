import Proofs.QuicFramesOutRISCV64SlowCopy
import Proofs.QuicFramesOutRISCV64MoveUtil
import Proofs.QuicFramesOutCryptoPlan

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
variable {n : Nat}

open Quic.HeapFree.RISCV64 (Condition)

variable {q : Quic.FramesOut.State}


open Quic.StreamFrame.Registered (ByteWrite Placed)
variable {i : Nat} {base : Bytes}

noncomputable def payloadTrace (α : Type) (a : Invocation) (q : Quic.FramesOut.State) :=
  (payloadTestLog a.b).map Observation.step ++
    if copyAligned a.b q (payloadStart a.b q) then fastTrace α a q else (slowLog a.b q).map Observation.step

theorem payloadOnly (α : Type) (a : Invocation) (q : Quic.FramesOut.State) :
    OnlyCalls (fun k => k = .copy) (payloadTrace α a q) := by
  unfold payloadTrace
  refine OnlyCalls.append (OnlyCalls.steps _ _) ?_
  split
  · unfold fastTrace
    refine OnlyCalls.append (OnlyCalls.append (OnlyCalls.steps _ _) ?_) (OnlyCalls.steps _ _)
    intro k x hit
    simp [alignedTrace] at hit
    exact hit.1
  · exact OnlyCalls.steps _ _

theorem payloadTraceEqual {q' : Quic.FramesOut.State} (same : Same q q') {other : Invocation}
    (buf : a.b = other.b) (calls : a.calls = other.calls) (α : Type) :
    payloadTrace α a q = payloadTrace α other q' := by
  have iff : copyAligned a.b q (payloadStart a.b q) ↔
      copyAligned other.b q' (payloadStart other.b q') := by
    rw [buf]
    unfold payloadStart offsetEnd
    rw [same.app.length]
    exact copyAlignedSame same _ _
  unfold payloadTrace
  rw [buf] at iff
  simp only [iff,fastTraceEqual same buf calls α,buf,slowSame same]

theorem throughPayload (e : Loaded l a) (z : CopyImage a) (rest : Children RAMMachine)
    (before : BeforePayload l a s q) (go : emitCrypto a.b q = true) :
    ∃ t, Route engine .linuxRV a.b (copyChildren a rest) (payloadTrace rest.Log a q) s t ∧
      PayloadDone l a t q ∧
      ∀ charge : rest.Log → Nat,
        cost (copyCharge charge) (payloadTrace rest.Log a q) ≤ 7 * sendCount a.b q + 36 := by
  obtain ⟨u,start,ptr⟩ := payloadTest e before
  have test : (payloadTestLog a.b).length ≤ 19 := Nat.le_of_ble_eq_true rfl
  unfold payloadTrace
  by_cases ok : copyAligned a.b q (payloadStart a.b q)
  · rw [if_pos ok] at ptr ⊢
    obtain ⟨t,run,done,bound⟩ := fastCopy e z rest ptr go ok
    refine ⟨t,.append (.block start (payloadTestScope e)) run,done,?_⟩
    intro charge
    rw [costAppend,costSteps]
    have := fastCost charge a q bound
    omega
  · rw [if_neg ok] at ptr ⊢
    obtain ⟨t,run,scope,done⟩ := slowCopy e ptr go ok
    refine ⟨t,.append (.block start (payloadTestScope e)) (.block run scope),done,?_⟩
    intro charge
    rw [costAppend,costSteps,costSteps]
    have := slowCost a.b q
    omega

end Quic.FramesOut.RISCV64
