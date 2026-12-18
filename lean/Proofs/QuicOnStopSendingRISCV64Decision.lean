import Proofs.QuicOnStopSendingRISCV64Scope
import Proofs.QuicOnStopSendingBaseline
import Expected.QuicOnStopSendingRISCV64Machine


noncomputable section
namespace Quic.OnStopSending.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStopSending.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def resetPath (a : Invocation) :=
  guardLog a.b (location a.input 48) ++
    (if already a.input then [] else setLog a.b (pointer a.input) (told a.input) ++ dropLog a.b)

def branch (a : Invocation) :=
  checkLog a.b ++ if (resolved a.input).offset = 0 then [] else resetPath a

def Release (a : Invocation) (o : Owned a.input) (log : List Observation) :=
  if (resolved a.input).offset = 0 then log = []
  else if already a.input then log = []
  else ∃ es, log = [.drop es] ∧ DropHistory (dropKey .linuxRV o) es ∧
    es.length ≤ 96 + 2424 * (o.tx.length + o.rx.length)

structure Answer (a : Invocation) (o : Owned a.input) (s : RAMMachine) : Prop where
  exit : Exiting a s
  state : Outcome a.input o (view (bytes a s) a.b.state)
  code : wordAt (bytes a s) a.b.output = BitVec.ofNat 64 (result a).error
  offset : wordAt (bytes a s) (a.b.output+8) = BitVec.ofNat 64 (result a).offset

theorem Resolved.copy (h : Resolved a s) (eq : bytes a t = bytes a s) : Resolved a t := by
  constructor <;> rw [eq]
  · exact h.arena
  · exact h.code
  · exact h.offset

theorem branchScope (e : Loaded load a) : Scoped .linuxRV a.b (branch a) := by
  apply Scoped.append (checkLogScope e)
  split
  · exact Scoped.empty
  next nz =>
    apply Scoped.append (guardLogScope e nz)
    split
    · exact Scoped.empty
    · exact (setScope e nz).append (dropLogScope e)

theorem decision (e : Loaded load a) (lease : DropLease a) (o : Owned a.input)
    (c : Resumed a s) (h : Resolved a s) :
    ∃ t log, Route engine .linuxRV a.b (children a) ((branch a).map Observation.step ++ log) s t ∧
      Release a o log ∧ Answer a o t := by
  obtain ⟨u,path,r,mem⟩ := test e c h
  have res := h.copy (t := u) mem
  have safe := branchScope e
  unfold destination at r
  by_cases z : (resolved a.input).offset = 0
  · rw [if_pos z] at r
    refine ⟨u,[],?_,?_,⟨r.base,r.pc,r.status⟩,o.bypass (fun p => p.1 z) res.arena,res.code,res.offset⟩
    · rw [List.append_nil]
      apply Route.block _ safe
      rw [branch,if_pos z,List.append_nil]; exact path
    · rw [Release,if_pos z]
  rw [if_neg z] at r
  obtain ⟨v,guarded,k,bytesEq⟩ := guard e res r z
  have data := res.copy (t := v) bytesEq
  unfold afterGuard at k
  by_cases bit : already a.input = true
  · rw [if_pos bit] at k
    have skip : ¬process (resolved a.input) := fun p => Bool.noConfusion (bit.symm.trans p.2)
    refine ⟨v,[],?_,?_,⟨k.base,k.pc,k.status⟩,o.bypass skip data.arena,data.code,data.offset⟩
    · rw [List.append_nil]
      apply Route.block _ safe
      rw [branch,if_neg z,resetPath,if_pos bit,List.append_nil]
      exact path.append guarded
    · rw [Release,if_neg z,if_pos bit]
  rw [if_neg bit] at k
  have active : process (resolved a.input) := ⟨z,show already a.input = false by simpa using bit⟩
  obtain ⟨w,change,marked,modified⟩ := put e data k z
  obtain ⟨y,call,child⟩ := issueDrop e modified marked
  obtain ⟨t,es,route,trace,bound,out,q,done⟩ := dropExecute e lease child o active
  obtain ⟨exit,code,offset⟩ := dropBack e lease child done
  refine ⟨t,[.drop es],?_,?_,exit,out,code,offset⟩
  · refine (Route.block ?_ safe).append route
    rw [branch,if_neg z,resetPath,if_neg bit]
    exact path.append (guarded.append (change.append call))
  · rw [Release,if_neg z,if_neg bit]
    exact ⟨es,rfl,trace,bound⟩

end Quic.OnStopSending.RISCV64
