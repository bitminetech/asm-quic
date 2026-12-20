import Proofs.QuicAppFramesRecordEffect
import Proofs.QuicAppFramesRISCV64PutReturn
import Proofs.QuicAddRefRISCV64Equal
import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesRISCV64GateImage
import Proofs.QuicAppFramesRISCV64RecordGrant

noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AppFrames.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {m : Bytes} {c : Recorded} {count : UInt64} {t : RAMMachine}

def recordLog (b : Buffers) (count : UInt64) : RecordLog :=
  AddRef.RISCV64.offsets.map fun off =>
    let pc := b.child .record + BitVec.ofNat 64 off
    ⟨pc, AddRef.RISCV64.fetches pc off, AddRef.RISCV64.reads b.packet (refKind .linuxRV b) off,
      AddRef.RISCV64.writes b.packet (refAddress b count) off⟩

theorem AtRecord.trace (h : AtRecord a m c s) (e : Loaded l a) (data : RecordData a.b m count) :
    AddRef.RISCV64.publicTrace (recordArgs a s) = recordLog a.b count := by
  unfold AddRef.RISCV64.publicTrace
  rw [h.location e data]
  rfl

theorem AtRecord.run (h : AtRecord a m c s) (e : Loaded l a) (z : RecordImage a)
    (data : RecordData a.b m count) (rest : Children RAMMachine) :
    let c := recordArgs a s
    let u := AddRef.RISCV64.returned c
    AddRef.RISCV64.run c u ∧
    (recordChildren a rest).witness .record s u (.inl (recordLog a.b count)) ∧
    ∀ v, AddRef.RISCV64.run c v → u = v := by
  intro c u
  obtain ⟨grant,_⟩ := h.granted e z data
  have ran := AddRef.RISCV64.fetched_retirement grant
  have obs := AddRef.RISCV64.observed_retirement grant
  have fp : AddRef.RISCV64.footprint := AddRef.RISCV64.linux_equal.memoryBounds.1
  have scope := (fp c grant _ u obs).2
  rw [h.trace e data] at obs scope
  refine ⟨ran,⟨⟨grant⟩,ran,obs,scope⟩,?_⟩
  intro v alt
  change AddRef.RISCV64.run (recordArgs a s) v at alt
  unfold AddRef.RISCV64.run at alt ran
  rw [ran] at alt
  exact (EStateM.Result.ok.inj alt).2

end Quic.AppFrames.RISCV64
