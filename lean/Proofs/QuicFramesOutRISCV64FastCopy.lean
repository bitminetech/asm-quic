import Proofs.QuicFramesOutRISCV64ResumeCopy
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


def payloadTestLog (b : Buffers) :=
  (payloadArgsLog b ++ spillLog b) ++ chooseCopyLog b

theorem payloadTest (e : Loaded l a) (before : BeforePayload l a s q) :
    ∃ t, Path engine .linuxRV a.b (payloadTestLog a.b) s t ∧
      Pointers l a t (if copyAligned a.b q (payloadStart a.b q) then 694 else 704) q := by
  obtain ⟨u,first,args⟩ := payloadArgs e before
  obtain ⟨v,stage,ptr⟩ := spill e args
  obtain ⟨t,check,out⟩ := chooseCopy e ptr
  exact ⟨t,(first.append stage).append check,out⟩

theorem payloadTestScope (e : Loaded l a) : Scoped .linuxRV a.b (payloadTestLog a.b) :=
  ((payloadArgsScope e).append (spillScope e)).append (chooseCopyScope e)

def pointCountLog (b : Buffers) : List Event :=
  [⟨address b.entry 694,fetchWidth (address b.entry 694) 694,[]⟩]

theorem pointCountScope (e : Loaded l a) : Scoped .linuxRV a.b (pointCountLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 694)
    (by change 694 + _ ≤ 1012;have := (fw 694).2;omega) (fw 694).1 noAccess) ?_
  exact .empty

theorem pointCount (e : Loaded l a) (before : Pointers l a s 694 q) :
    ∃ t, Path engine .linuxRV a.b (pointCountLog a.b) s t ∧ BeforeCopy l a t q := by
  have h := before.active
  have p := h.atSite
  obtain ⟨step,p1⟩ := one_addi e p (src := 2) (dst := 12) (by decide +kernel)
    (inst694 s (e.controls _ p.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h.sp 224 rfl
  let u := regStep l.actualEntry 694 s 12 (cell .linuxRV a.b 224)
  change At (a := a) l u 696 at p1
  rw [pointCountLog,e.located.entry]
  exact ⟨u,step.path,h.regNext p1 (by decide),before.dst.regKeep (by decide),
    before.src.regKeep (by decide),word_set (validReg _ (by decide)) _,before.state⟩

noncomputable def fastTrace (α : Type) (a : Invocation) (q : Quic.FramesOut.State) :=
  ((pointCountLog a.b).map Observation.step ++ alignedTrace α a q) ++
    (resumeCopyLog a.b).map Observation.step

theorem fastCopy (e : Loaded l a) (z : CopyImage a) (rest : Children RAMMachine)
    (before : Pointers l a s 694 q) (go : emitCrypto a.b q = true)
    (ok : copyAligned a.b q (payloadStart a.b q)) :
    ∃ t, Route engine .linuxRV a.b (copyChildren a rest) (fastTrace rest.Log a q) s t ∧
      PayloadDone l a t q ∧
      (copyEvents a q (payloadStart a.b q)).length ≤ 7 * sendCount a.b q + 9 := by
  obtain ⟨u,step,args⟩ := pointCount e before
  obtain ⟨v,run,out,len⟩ := throughCopyCall e z rest args go ok
  obtain ⟨t,last,done⟩ := resumeCopy e out
  exact ⟨t,.append (.append (.block step (pointCountScope e)) run)
    (.block last (resumeCopyScope e)),done,len⟩

theorem fastTraceEqual {q' : Quic.FramesOut.State} (same : Same q q') {other : Invocation}
    (buf : a.b = other.b) (calls : a.calls = other.calls) (α : Type) :
    fastTrace α a q = fastTrace α other q' := by
  unfold fastTrace alignedTrace copyEvents payload payloadStart offsetEnd sourceAt
  rw [buf,calls,same.app.length,same.sent,sendCountSame same]

theorem fastCost {α : Type} (charge : α → Nat) (a : Invocation) (q : Quic.FramesOut.State)
    (bound : (copyEvents a q (payloadStart a.b q)).length ≤ 7 * sendCount a.b q + 9) :
    cost (copyCharge charge) (fastTrace α a q) ≤ 7 * sendCount a.b q + 17 := by
  have setup : (pointCountLog a.b).length ≤ 4 := Nat.le_of_ble_eq_true rfl
  have finish : (resumeCopyLog a.b).length ≤ 3 := Nat.le_of_ble_eq_true rfl
  have run : cost (copyCharge charge) (alignedTrace α a q) =
      1 + (copyEvents a q (payloadStart a.b q)).length := by
    simp [alignedTrace,cost,copyCharge]
  simp only [fastTrace,costAppend,costSteps]
  omega

end Quic.FramesOut.RISCV64
