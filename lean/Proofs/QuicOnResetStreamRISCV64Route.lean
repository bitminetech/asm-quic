import Proofs.QuicOnResetStreamRISCV64Scope
import Proofs.QuicOnResetStreamRISCV64Decision
import Proofs.QuicOnResetStreamRISCV64LimitChild


noncomputable section
namespace Quic.OnResetStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnResetStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def changes (a : Invocation) (es : List Event) :=
  (setLog a.b (pointer a.input) (connection a.input) ++ dropLog a.b).map Observation.step ++ [.drop es]

def validation (a : Invocation) (es : List Event) :=
  (prepareLog a.b).map Observation.step ++ [.limits (creditTrace a)] ++
    (decisionLog a.b).map Observation.step ++
    if creditError a.input = 0#64 then changes a es else []

def branch (a : Invocation) (es : List Event) :=
  (checkLog a.b).map Observation.step ++
    if (resolved a.input).offset = 0 then [] else
      (guardLog a.b (location a.input 48)).map Observation.step ++
        if already a.input then [] else validation a es

def Release (a : Invocation) (o : Owned a.input) (es : List Event) :=
  accepted (resolved a.input) (conn a.input) a.input.size →
    DropHistory (dropKey .linuxRV o) es ∧ es.length ≤ 32 + 2424 * o.rx.length

structure Answer (a : Invocation) (o : Owned a.input) (s : RAMMachine) : Prop where
  exit : Exiting a s
  state : Outcome a.input o (view (bytes a s) a.b.state)
  code : wordAt (bytes a s) a.b.output = BitVec.ofNat 64 (transport (resolved a.input) (conn a.input) a.input.size)
  offset : wordAt (bytes a s) (a.b.output+8) = selected a.input

theorem Resolved.copy (h : Resolved a s) (eq : bytes a t = bytes a s) : Resolved a t := by
  constructor <;> rw [eq]
  · exact h.arena
  · exact h.code
  · exact h.offset

theorem skipAnswer (o : Owned a.input) (h : Resolved a s) (exit : Exiting a s)
    (off : ¬checkSize (resolved a.input)) : Answer a o s := by
  refine ⟨exit,o.bypass (fun h => off h.1) h.arena,?_,h.offset⟩
  rw [transport,if_neg off]
  exact h.code

theorem handle (e : Loaded load a) (lease : DropLease a) (limits : LimitLease a)
    (o : Owned a.input) (c : Resumed a s) (h : Resolved a s) :
    ∃ t es, Route engine .linuxRV a.b (children a) (branch a es) s t ∧
      Release a o es ∧ Answer a o t := by
  obtain ⟨u,path,r,mem⟩ := test e c h
  have res := h.copy (t := u) mem
  have check := Route.block (c := children a) path (checkLogScope e)
  unfold destination at r
  by_cases z : (resolved a.input).offset = 0
  · rw [if_pos z] at r
    have off : ¬checkSize (resolved a.input) := fun h => h.1 z
    refine ⟨u,[],?_,fun ok => False.elim (off ok.1),skipAnswer o res ⟨r.base,r.pc,r.status⟩ off⟩
    rw [branch,if_pos z,List.append_nil]
    exact check
  rw [if_neg z] at r
  obtain ⟨v,guarded,k,bytesEq⟩ := guard e res r z
  have data := res.copy (t := v) bytesEq
  have gate := Route.block (c := children a) guarded (guardLogScope e z)
  unfold afterGuard at k
  by_cases bit : already a.input = true
  · rw [if_pos bit] at k
    have off : ¬checkSize (resolved a.input) := fun h => Bool.noConfusion (bit.symm.trans h.2)
    refine ⟨v,[],?_,fun ok => False.elim (off ok.1),skipAnswer o data ⟨k.base,k.pc,k.status⟩ off⟩
    rw [branch,if_neg z,if_pos bit,List.append_nil]
    exact check.append gate
  rw [if_neg bit] at k
  have active : checkSize (resolved a.input) := ⟨z,show already a.input = false by simpa using bit⟩
  obtain ⟨w,setup,ready⟩ := prepare e k
  obtain ⟨y,call,limited⟩ := limitChild e limits ready z data.arena
  obtain ⟨result,checked⟩ := assessed e ready z data.arena data.offset limited
  obtain ⟨t,judge,p,equal⟩ := decision e result checked
  have trace := ((Route.block setup (prepareLogScope e)).append call).append
    (Route.block judge (decisionLogScope e))
  have seen : CheckedLimits a.input (bytes a t) := by rw [equal]; exact checked
  have code : BitVec.ofNat 64 (transport (resolved a.input) (conn a.input) a.input.size) =
      creditError a.input := by
    rw [transport,if_pos active,BitVec.ofNat_toNat]
    rfl
  unfold afterCredit at p
  by_cases zero : creditError a.input = 0#64
  · rw [if_pos zero] at p
    have ok := (credit_zero a.input).mp zero
    obtain ⟨x,change,marked,modified⟩ := put e o seen p z ok
    obtain ⟨b,jump,child⟩ := issueDrop e modified marked
    obtain ⟨last,es,route,log,bound,out,q,done⟩ := dropExecute e lease child o ⟨active,ok⟩
    obtain ⟨exit,error,offset⟩ := dropBack e lease child done
    refine ⟨last,es,?_,fun _ => ⟨log,bound⟩,exit,out,error.trans code.symm,offset⟩
    rw [branch,if_neg z,if_neg bit,validation,if_pos zero]
    exact check.append (gate.append (trace.append
      ((Route.block (change.append jump) ((setScope e z).append (dropLogScope e))).append route)))
  rw [if_neg zero] at p
  have bad := mt (credit_zero a.input).mpr zero
  have skip : ¬accepted (resolved a.input) (conn a.input) a.input.size := fun h => bad h.2
  have arena := seen.arena
  rw [afterLimits,if_neg bad] at arena
  refine ⟨t,[],?_,fun ok => False.elim (skip ok),⟨p.base,p.pc,p.status⟩,
    o.bypass skip arena,seen.code.trans code.symm,seen.offset⟩
  rw [branch,if_neg z,if_neg bit,validation,if_neg zero,List.append_nil]
  exact check.append (gate.append trace)

end Quic.OnResetStream.RISCV64
