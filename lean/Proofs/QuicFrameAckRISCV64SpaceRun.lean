import Proofs.QuicFrameAckRISCV64DecoderRun
import Expected.QuicFrameAckRISCV64SpaceCall
import Proofs.QuicFrameAckRISCV64SpaceEntry
import Proofs.QuicSpaceRV

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FrameAck.Registered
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

variable {slots temps : Slots} {k : SpaceID} {t : RAMMachine}

theorem spaceRaw_unique {u : RAMMachine} (left : spaceRaw s t) (right : spaceRaw s u) :
    t = u := by
  unfold spaceRaw at left right
  have same := left.symm.trans right
  cases same
  rfl


def pnKey (b : Buffers) (k : SpaceID) : Space.Registered.Public :=
  ⟨b.child .space,spaceIn .linuxRV b,spaceOut .linuxRV b,childSP .linuxRV b,resume b k.call⟩

def pnTrace (b : Buffers) (k : SpaceID) :=
  Space.Registered.trace .linuxRV (pnKey b k)

private theorem keepAdvance {s u : RAMMachine} {pc : Address} {r : Register} {val : RegisterType r}
    (h : RetainsRegs s u) : RetainsRegs s (Space.RISCV64.advance u pc r val) :=
  ((h.set _ _).set _ _).set _ _

private theorem preservesRegisters (q : Space.RISCV64.CallState) :
    RetainsRegs q.entry (Space.RISCV64.call7 q) := by
  have head : RetainsRegs q.entry (Space.RISCV64.call4 q) :=
    by
      iterate 4 apply keepAdvance
      exact RetainsRegs.refl _
  have store : RetainsRegs q.entry (Space.RISCV64.call5 q) :=
    ((head.set _ _).wordStore _ _).set _ _
  have status : RetainsRegs q.entry (Space.RISCV64.call6 q) := keepAdvance store
  exact (((status.set _ _).set _ _).set _ _)

structure SpaceEvidence (a : Invocation) (k : SpaceID) (s t : RAMMachine) : Prop where
  pc : t.regs.get? .PC = some (resume a.b k.call)
  keeps : ∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x10 → r ≠ .x12 → t.regs.get? r = s.regs.get? r
  present : RetainsRegs s t
  mem : t.mem = (patch s (a.physical (spaceOut .linuxRV a.b)) 8 (k.offset)).mem

theorem AtSpace.run (h : AtSpace a m slots temps k s) (e : Loaded l a) (z : SpaceImage a)
    (rest : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b (decoderChildren a (spaceChildren a rest))
      [.nested .space (.inr (.inl (pnTrace a.b k)))] s t ∧ SpaceEvidence a k s t := by
  have value : Space.Registered.result k.value = k.offset := by cases k <;> rfl
  obtain ⟨c,call,map,stack,entry⟩ := h.entry e z
  let d := (a.calls (k.call.index .linuxRV))
  let proof := Space.RISCV64.linux_equal
  obtain ⟨after,go⟩ := proof.terminationAndBounds.1 d (pnState c s) entry
  let t := after.machine
  let es := Space.RISCV64.events (pnState c s)
  have run : Space.RISCV64.registered.fetched d (pnState c s) es (pnState c t) :=
    ⟨rfl,go.2.1,rfl,go.2.2.2⟩
  have raw : spaceRaw s t := run.2.1
  have abi := proof.callingConvention.2 _ _ _ _ entry run
  have mem := (proof.referenceOutput _ _ _ _ entry run).1
  have trace := proof.publicControlAndAddresses.1 _ _ _ _ entry run
  have fp := proof.memoryBounds _ _ _ _ entry run
  have ret : d.actualCall + 4 = resume a.b k.call := (resume_eq e k.call).symm
  have publicKey : Space.RISCV64.registered.publicKey d (pnState c s) = pnKey a.b k := by
    change Space.Registered.Public.mk d.actualEntry c.p.input c.p.output c.stack (d.actualCall+4) = _
    rw [call,stack,ret,show d.actualEntry = _ from spaceTarget k e]
    rfl
  have log : es = pnTrace a.b k := trace.trans (congrArg (Space.Registered.trace .linuxRV) publicKey)
  have evidence : SpaceEvidence a k s t := by
    have origin : c.p.entry = s := by rw [call];rfl
    have valid : Space.Registered.validIndex c.p.index := by rw [c.index];exact entry.index
    have final := (Space.RISCV64.retirement_prefixes c valid).2.2.2.2.2.2
    rw [origin] at final
    have same : t = Space.RISCV64.call7 c.p := spaceRaw_unique raw final
    have present := preservesRegisters c.p
    rw [origin,← same] at present
    refine ⟨abi.1.trans (congrArg some ret),abi.2,present,?_⟩
    change t.mem = (Quic.RISCV64.WordRAM.patchWord s c.p.physical (Space.Registered.result
      (mappedBytes c.mapping c.p.input 8))).mem at mem
    rw [call,map] at mem
    change t.mem = (Quic.RISCV64.WordRAM.patchWord s _ (Space.Registered.result
      (mappedBytes (mapping a s) (spaceIn .linuxRV a.b) 8))).mem at mem
    rw [h.index e,value] at mem
    exact mem
  refine ⟨t,?_,evidence⟩
  rw [← log]
  have site : (callSite (k.call.index .linuxRV)).kind = .space := by
    cases k <;> rfl
  refine Route.call .space (Call.choose.present .linuxRV) h.pcEq raw ?_
    (fun _ right => spaceRaw_unique raw right)
  exact ⟨_,site,c,by rw [call];rfl,map,by rw [call];rfl,entry,run,fp⟩

end Quic.FrameAck.RISCV64
