import Proofs.QuicCertExtsRISCV64ChildMemory
import Expected.QuicCertExtsRISCV64Machine

noncomputable section
namespace Quic.CertExts.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


def derLog (b : Buffers) (j : Site) (i : Nat) (bs : List UInt8) : Observation :=
  .der (derTrace (derKey .linuxRV b j i bs))

structure Resumed (a : Invocation) (s t : RAMMachine) (j : Site) (i : Nat) (bs : List UInt8) : Prop where
  frame : Framed a t
  bank : Bank a (bytes a t)
  pc : t.regs.get? .PC = some (a.b.resume .linuxRV j)
  status : t.regs.get? .x10 = some ((DerNext.results (derKey .linuxRV a.b j i bs)).1)
  kept : ControlsAgree s t
  memory : bytes a t = derEffect .linuxRV a.b (bytes a s) (DerNext.results (derKey .linuxRV a.b j i bs)).2

theorem runDer (e : Loaded load a) {j : Site} {i : Nat} {bs : List UInt8}
    (within : Within a.b i bs.length)
    (f : Framed a s) (bank : Bank a (bytes a s)) (stage : Staged a s j i bs) :
    ∃ t, Route engine .linuxRV a.b (children a.callee) [derLog a.b j i bs] s t ∧
      Resumed a s t j i bs := by
  obtain ⟨key,loaded⟩ := stagedEntry e within stage
  obtain ⟨t,path,pc,status,protectedRegs,mem⟩ :=
    applyDer e.link j (guest a s) stage.pc (by rw [e.link.resume]; exact stage.link) loaded _ key
  rw [e.link.resume] at pc
  obtain ⟨post,bytesEq⟩ := derMemory e f protectedRegs.1 mem
  refine ⟨t,path,post,?_,pc,status,protectedRegs.1,bytesEq⟩
  rw [bytesEq]
  exact bank_update e bank (derChanges e.geometry _ _).localChange

def policyLog (b : Buffers) (bs : List UInt8) : Observation :=
  .policy (Quic.ExtUnderstood.RISCV64.trace (policyKey .linuxRV b bs))

structure PolicyResumed (a : Invocation) (s t : RAMMachine) (bs : List UInt8) : Prop where
  frame : Framed a t
  bank : Bank a (bytes a t)
  pc : t.regs.get? .PC = some (a.b.policyResume .linuxRV)
  status : t.regs.get? .x10 = some 0
  kept : ControlsAgree s t
  memory : bytes a t = written (bytes a s) (a.b.slot .linuxRV 80) (ExtUnderstood.reference bs).2

theorem runPolicy (e : Loaded load a) {bs : List UInt8}
    (len : bs.length = 3)
    (f : Framed a s) (bank : Bank a (bytes a s)) (stage : PolicyStaged a s bs) :
    ∃ t, Route engine .linuxRV a.b (children a.callee) [policyLog a.b bs] s t ∧
      PolicyResumed a s t bs := by
  obtain ⟨key,loaded⟩ := policyEntry e len stage
  obtain ⟨t,path,pc,status,protectedRegs,mem⟩ :=
    applyPolicy a.callee a.b (policyGuest a s) stage.pc loaded _ key
  rw [e.link.policyReturn] at pc
  obtain ⟨mid,writtenBytes⟩ := childPatch e f (oidGrant (a := a) e.geometry) (ExtUnderstood.reference bs).2
  obtain ⟨post,eq⟩ := childEnd f mid (u := t) protectedRegs.1 mem
  have bytesEq := eq.trans writtenBytes
  refine ⟨t,path,post,?_,pc,status,protectedRegs.1,bytesEq⟩
  rw [bytesEq]
  exact bank_update e bank (policyChanges e.geometry _ _)

end Quic.CertExts.RISCV64
