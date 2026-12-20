import Proofs.QuicAddRefRISCV64Equal
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64AddGrant

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFrame.Registered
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

variable {fit : representable a.b.q} {t : RAMMachine}

def addLog (b : Buffers) : AddLog :=
  AddRef.RISCV64.offsets.map fun off =>
    let pc := b.child .append + BitVec.ofNat 64 off
    ⟨pc, AddRef.RISCV64.fetches pc off, AddRef.RISCV64.reads b.packet (localPtr .linuxRV b 64) off,
      AddRef.RISCV64.writes b.packet (recordSlot b) off⟩

theorem AtAdd.trace (h : AtAdd a fit s) (e : Loaded l a) :
    AddRef.RISCV64.publicTrace (addArgs a s) = addLog a.b := by
  unfold AddRef.RISCV64.publicTrace
  rw [h.location e]
  rfl

theorem AtAdd.run (h : AtAdd a fit s) (e : Loaded l a) (z : AddImage a) (rest : Children RAMMachine) :
    let c := addArgs a s
    let u := AddRef.RISCV64.returned c
    AddRef.RISCV64.run c u ∧
    (addChildren a rest).witness .append s u (.inl (addLog a.b)) ∧
    ∀ v, AddRef.RISCV64.run c v → u = v := by
  intro c u
  obtain ⟨grant,_⟩ := h.granted e z
  have ran := AddRef.RISCV64.fetched_retirement grant
  have obs := AddRef.RISCV64.observed_retirement grant
  have fp : AddRef.RISCV64.footprint := AddRef.RISCV64.linux_equal.memoryBounds.1
  have scope := (fp c grant _ u obs).2
  rw [h.trace e] at obs scope
  refine ⟨ran,⟨⟨grant⟩,ran,obs,scope⟩,?_⟩
  intro v alt
  change AddRef.RISCV64.run (addArgs a s) v at alt
  unfold AddRef.RISCV64.run at alt ran
  rw [ran] at alt
  exact (EStateM.Result.ok.inj alt).2

end Quic.StreamFrame.RISCV64
