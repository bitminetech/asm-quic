import Expected.QuicOnAckRISCV64SpaceCall
import Expected.QuicOnAckRISCV64RecordCall
import Proofs.QuicOnAckRISCV64RecordEntry
import Proofs.QuicRecordAtRVBaseline

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {origin : RAMMachine}
variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots : List (Nat × Address)} {k : Pass} {i : Address} {t : RAMMachine}

theorem recordRaw_unique {u : RAMMachine} (left : recordRaw s t) (right : recordRaw s u) :
    t = u := by
  unfold recordRaw at left right
  have same := left.symm.trans right
  cases same
  rfl


def recordKey (b : Buffers) (k : Pass) : RecordAt.Registered.Public :=
  ⟨b.child .recordAt,b.connection,recordIn .linuxRV b,recordOut .linuxRV b,childSP .linuxRV b,resume b k.call⟩

def recordTrace (b : Buffers) (k : Pass) :=
  RecordAt.Registered.trace .linuxRV (recordKey b k)

private theorem keepAdvance {s u : RAMMachine} {pc : Address} {r : Register} {val : RegisterType r}
    (h : RetainsRegs s u) : RetainsRegs s (RecordAt.RISCV64.advance u pc r val) :=
  ((h.set _ _).set _ _).set _ _

private theorem preservesRegisters (q : RecordAt.RISCV64.CallState) :
    RetainsRegs q.entry (RecordAt.RISCV64.call15 q) := by
  have head : RetainsRegs q.entry (RecordAt.RISCV64.call12 q) :=
    by
      iterate 12 apply keepAdvance
      exact RetainsRegs.refl _
  have store : RetainsRegs q.entry (RecordAt.RISCV64.call13 q) :=
    ((head.wordStore _ _).set _ _).set _ _
  have status : RetainsRegs q.entry (RecordAt.RISCV64.call14 q) := keepAdvance store
  exact (((status.set _ _).set _ _).set _ _)

structure RecordEvidence (a : Invocation) (k : Pass) (value : Address) (s t : RAMMachine) : Prop where
  pc : t.regs.get? .PC = some (resume a.b k.call)
  keeps : ∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x10 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → t.regs.get? r = s.regs.get? r
  present : RetainsRegs s t
  mem : t.mem = (patch s (a.physical (recordOut .linuxRV a.b)) 8 value).mem

theorem AtRecord.run (h : AtRecord (origin := origin) a m slots k i s) (e : Loaded l a) (z : RecordImage a)
    (scan : Scannable a.b m i) (rest : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b (spaceChildren a (recordChildren a rest))
      [.nested .recordAt (.inr (.inl (recordTrace a.b k)))] s t ∧ RecordEvidence a k (recordInput a.b m i).word s t := by
  obtain ⟨c,call,map,stack,entry⟩ := h.entry e z scan
  let d := (a.calls (k.call.index .linuxRV))
  let proof := RecordAt.RISCV64.linux_equal
  obtain ⟨after,go⟩ := proof.terminationAndBounds.1 d (recordState c s) entry
  let t := after.machine
  let es := RecordAt.RISCV64.events (recordState c s)
  have run : RecordAt.RISCV64.registered.fetched d (recordState c s) es (recordState c t) :=
    ⟨rfl,go.2.1,rfl,go.2.2.2⟩
  have raw : recordRaw s t := run.2.1
  have abi := proof.callingConvention.2 _ _ _ _ entry run
  have mem := (proof.referenceOutput _ _ _ _ entry run).1
  have trace := proof.publicControlAndAddresses.1 _ _ _ _ entry run
  have fp := proof.memoryBounds _ _ _ _ entry run
  have ret : d.actualCall + 4 = resume a.b k.call := (resume_eq e k.call).symm
  have publicKey : RecordAt.RISCV64.registered.publicKey d (recordState c s) = recordKey a.b k := by
    change RecordAt.Registered.Public.mk d.actualEntry c.p.input c.p.indexPtr c.p.output c.stack (d.actualCall+4) = _
    rw [call,stack,ret,show d.actualEntry = _ from recordTarget k e]
    rfl
  have log : es = recordTrace a.b k := trace.trans (congrArg (RecordAt.Registered.trace .linuxRV) publicKey)
  have evidence : RecordEvidence a k (recordInput a.b m i).word s t := by
    have origin : c.p.entry = s := by rw [call];rfl
    have final := RecordAt.RISCV64.execution c
    rw [origin] at final
    have same : t = RecordAt.RISCV64.call15 c.p := recordRaw_unique raw final
    have present := preservesRegisters c.p
    rw [origin,← same] at present
    refine ⟨abi.1.trans (congrArg some ret),abi.2,present,?_⟩
    have input : RecordAt.RISCV64.inputWords (recordState c s) = recordInput a.b m i := by
      simp only [RecordAt.RISCV64.inputWords,recordState,call,map];exact h.input e
    change t.mem = (Quic.RISCV64.WordRAM.patchWord s c.p.physical
      (RecordAt.RISCV64.inputWords (recordState c s)).word).mem at mem
    rw [input,call] at mem
    exact mem
  refine ⟨t,?_,evidence⟩
  rw [← log]
  have site : (callSite (k.call.index .linuxRV)).kind = .recordAt := by
    cases k <;> rfl
  refine Route.call .recordAt (Call.lookup.present .linuxRV) h.pcEq raw ?_
    (fun _ right => recordRaw_unique raw right)
  exact ⟨_,site,c,by rw [call];rfl,map,by rw [call];rfl,entry,run,fp⟩

end Quic.OnAck.RISCV64
