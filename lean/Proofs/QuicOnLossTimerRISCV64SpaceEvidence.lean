import Proofs.QuicOnLossTimerRISCV64SpaceGrant
import Proofs.QuicOnLossTimerWords

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {k : Lookup} {x : Address}


variable {es : List Space.Registered.TraceEvent}

def pnKey (p : Buffers) (k : Lookup) : Space.Registered.Public :=
  ⟨p.child .space,p.pnInput .linuxRV,p.pnOutput .linuxRV,
    p.fp .linuxRV,p.resume .linuxRV k.index⟩

def pnTrace (a : Invocation) (k : Lookup) :=
  Space.Registered.trace .linuxRV (pnKey a.b k)

structure SpaceEvidence (a : Invocation) (k : Lookup) (x : Address) (s t : RAMMachine) : Prop where
  pc : t.regs.get? .PC = some (a.b.resume .linuxRV k.index)
  keeps : ∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x10 → r ≠ .x12 → t.regs.get? r = s.regs.get? r
  scratch12 : (t.regs.get? .x12).isSome
  mem : t.mem = (patch s (a.physical (a.b.pnOutput .linuxRV)) 8 (Space.Registered.result x)).mem

theorem SpaceStart.evidence (h : SpaceStart a k x s) (e : Loaded load a) (z : SpaceEnv a) :
    ∃ es t, SpaceRun a (a.calls k.index) s es t ∧ SpaceEvidence a k x s t ∧
      es = pnTrace a k ∧ es.length ≤ 7 ∧ Space.Registered.Footprint .linuxRV (pnKey a.b k) := by
  let p := buffers a
  have bound := e.bound
  obtain ⟨c,cf,map,sp,entry⟩ := h.grant e z
  obtain ⟨u,run⟩ := Space.RISCV64.linux_equal.terminationAndBounds.1
    (a.calls k.index) (pnState c s) entry
  let t := u.machine
  let es := Space.RISCV64.events (pnState c s)
  have go : Space.RISCV64.registered.fetched (a.calls k.index) (pnState c s) es (pnState c t) :=
    ⟨rfl,run.2.1,rfl,run.2.2.2⟩
  refine ⟨es,t,⟨c,map,?_,entry,go⟩,?_⟩
  · rw [cf];rfl
  let m := Space.RISCV64.registered
  have proof := Space.RISCV64.linux_equal
  have abi := proof.callingConvention.2 _ _ _ _ entry go
  have mem := (proof.referenceOutput _ _ _ _ entry go).1
  have trace := proof.publicControlAndAddresses.1 _ _ _ _ entry go
  have footprint := proof.memoryBounds _ _ _ _ entry go
  have publicKey : m.publicKey (a.calls k.index) (pnState c s) = pnKey a.b k := by
    change Space.Registered.Public.mk _ c.p.input c.p.output c.stack _ = _
    have ret : (a.calls k.index).actualCall + 4 = a.b.resume .linuxRV k.index := bound.returning k
    rw [cf,sp,bound.lookup k,ret]
    rfl
  refine ⟨⟨?_,abi.2,?_,?_⟩,?_,?_,?_⟩
  · exact abi.1.trans (congrArg some (bound.returning k))
  · have valid : Space.Registered.validIndex c.p.index := by
      rw [c.index];exact entry.index
    have seven := (Space.RISCV64.retirement_prefixes c valid).2.2.2.2.2.2
    have origin : c.p.entry = s := by rw [cf];rfl
    rw [origin] at seven
    have same : t = Space.RISCV64.call7 c.p := spaceRaw_unique go.2.1 seven
    rw [same]
    let q := c.p
    change ((Space.RISCV64.call7 q).regs.get? .x12).isSome = true
    unfold Space.RISCV64.call7 Space.RISCV64.call6 Space.RISCV64.advance
    simp only [read_put_other _ _ _ _ (by decide : Register.x12 ≠ .PC),
      read_put_other _ _ _ _ (by decide : Register.x12 ≠ .nextPC),
      read_put_other _ _ _ _ (by decide : Register.x12 ≠ .x10)]
    unfold Space.RISCV64.call5
    rw [read_put_other _ _ _ _ (by decide : Register.x12 ≠ .PC)]
    change ((put (Space.RISCV64.call4 q) .nextPC (q.pc + 16)).regs.get? .x12).isSome = true
    unfold Space.RISCV64.call4 Space.RISCV64.advance
    rw [read_put_other _ _ _ _ (by decide : Register.x12 ≠ .nextPC),
      read_put_other _ _ _ _ (by decide : Register.x12 ≠ .PC),read_put]
    rfl
  · change t.mem = (Quic.RISCV64.WordRAM.patchWord s c.p.physical (Space.Registered.result (mappedBytes c.mapping c.p.input 8))).mem at mem
    rw [cf,map] at mem
    change t.mem = (Quic.RISCV64.WordRAM.patchWord s _ (Space.Registered.result
      (mappedBytes (mapping a s) (a.b.pnInput .linuxRV) 8))).mem at mem
    rw [h.index] at mem
    exact mem
  · exact trace.trans (congrArg (Space.Registered.trace .linuxRV) publicKey)
  · rw [trace];exact Nat.le_refl _
  · rw [← publicKey]
    exact footprint


end Quic.OnLossTimer.RISCV64
