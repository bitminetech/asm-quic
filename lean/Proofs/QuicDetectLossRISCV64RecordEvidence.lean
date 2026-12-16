import Proofs.QuicDetectLossLookupAreas
import Expected.QuicDetectLossRISCV64RecordRaw
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64RecordChild
import Proofs.QuicDetectLossGeometry

noncomputable section
namespace Quic.DetectLoss.Machine.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {d : Children l} {i : Nat} {item : Expected.Slot}

variable {es : List RecordAt.Registered.TraceEvent}

def recordKey (a : Invocation) : RecordAt.Registered.Public :=
  let p := buffers a
  ⟨childEntry p .record,connection a,p.work .linuxRV,p.lookupOut .linuxRV,p.childSP .linuxRV,linkPC p .record⟩

def recordTrace (a : Invocation) := RecordAt.Registered.trace .linuxRV (recordKey a)

structure RecordEvidence (a : Invocation) (s t : RAMMachine) (item : Expected.Slot) : Prop where
  pc : t.regs.get? .PC = some (linkPC (buffers a) .record)
  keeps : ∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x10 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → t.regs.get? r = s.regs.get? r
  scratch : Scratch t
  mem : t.mem = (patch s (a.physical ((buffers a).lookupOut .linuxRV)) 8 (BitVec.ofNat 64 item.offset)).mem

theorem RecordRun.evidence (run : RecordRun a (d.load .record) s es t) (e : Loaded l a)
    (h : RecordStart a s i) (valid : a.input.x.space ≤ 2) (atSlot : a.input.x.occupied[i]? = some item) :
    RecordEvidence a s t item ∧ es = recordTrace a ∧ es.length ≤ 15 ∧
      RecordAt.Registered.Footprint .linuxRV (recordKey a) := by
  let p := buffers a
  have bound := bound_calls e d
  have result := (h.lookup e valid atSlot).word
  obtain ⟨c,cf,map,sp,entry,go⟩ := run
  have call : c.p = recordCall a s := cf.trans (h.call_eq e d).symm
  let m := RecordAt.RISCV64.registered
  have proof := RecordAt.RISCV64.linux_equal
  have abi := proof.callingConvention.2 _ _ _ _ entry go
  have mem := (proof.referenceOutput _ _ _ _ entry go).1
  have trace := proof.publicControlAndAddresses.1 _ _ _ _ entry go
  have footprint := proof.memoryBounds _ _ _ _ entry go
  have publicKey : m.publicKey (d.load .record) (recordState c s) = recordKey a := by
    change RecordAt.Registered.Public.mk _ c.p.input c.p.indexPtr c.p.output c.stack _ = _
    rw [call,sp,destination bound]
    have ret : (d.load .record).actualCall + 4 = linkPC (buffers a) .record :=
      continuation_eq bound .record
    rw [ret]
    dsimp only [recordKey]
    rw [show (buffers a).childSP .linuxRV = (buffers a).frameBase .linuxRV from BitVec.sub_zero _]
    rfl
  have input : RecordAt.RISCV64.inputWords (recordState c s) = recordWords a s := by
    simp only [RecordAt.RISCV64.inputWords,recordState,call,map,recordCall,work_base];rfl
  refine ⟨⟨abi.1.trans (congrArg some (continuation_eq bound .record)),abi.2,?_,?_⟩,?_,?_,?_⟩
  · have final := RecordAt.RISCV64.execution c
    have origin : c.p.entry = s := by rw [call];rfl
    rw [origin] at final
    have same : t = RecordAt.RISCV64.call15 c.p := recordRaw_unique go.2.1 final
    rw [same]
    exact Scratch.recordCall (by rw [origin];exact h.scratch)
  · change t.mem = (Quic.RISCV64.WordRAM.patchWord s c.p.physical
      (RecordAt.RISCV64.inputWords (recordState c s)).word).mem at mem
    rw [input,result,call] at mem
    exact mem
  · exact trace.trans (congrArg (RecordAt.Registered.trace .linuxRV) publicKey)
  · rw [trace];exact Nat.le_refl _
  · rw [← publicKey];exact footprint

end Quic.DetectLoss.Machine.RISCV64
