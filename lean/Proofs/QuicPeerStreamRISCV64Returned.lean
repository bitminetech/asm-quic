import Expected.QuicPeerStreamRISCV64LookupRun
import Proofs.QuicStreamFindRISCV64Equal
import Proofs.QuicPeerStreamRISCV64LookupReady

noncomputable section
namespace Quic.PeerStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem lookupChecked : lookupCoverage := StreamFind.RISCV64.linux_equal

theorem lookupUnique {u : RAMMachine} (first : lookupRun a s t) (other : lookupRun a s u) : t = u := by
  obtain ⟨_,f⟩ := first
  obtain ⟨_,g⟩ := other
  exact (StreamFind.RISCV64.Complete.deterministic f g).2

structure Returned (a : Invocation) (s t : RAMMachine) : Prop where
  run : lookupRun a s t
  witness : lookupWitness a s t (StreamFind.Registered.trace .linuxRV (searchKey a))
  status : t.regs.get? .x10 = some 0
  pc : t.regs.get? .PC = some (a.b.lookupRet .linuxRV)
  saved : StreamFind.RISCV64.ControlsAgree s t
  mem : t.mem = (Quic.RISCV64.WordRAM.patchWord s (a.physical (a.b.lookupOut .linuxRV)) (searchKey a).word).mem

theorem Looking.execute (e : Loaded load a) (lease : LookupLease a) (c : Looking a s) :
    ∃ t, Returned a s t := by
  obtain ⟨d,h⟩ := c.call e lease
  let u := asLookup a s d
  have entry := h.ready e lease c
  have cov : Equal StreamFind.RISCV64.registered.Requirements := lookupChecked
  obtain ⟨v,run⟩ := cov.terminationAndBounds.1 a.calls.lookup u entry
  have status := cov.referenceStatus _ _ _ _ entry run
  have mem := (cov.referenceOutput _ _ _ _ entry run).1
  obtain ⟨pc,saved⟩ := cov.callingConvention.2 _ _ _ _ entry run
  have key : StreamFind.RISCV64.registered.key a.calls.lookup u = searchKey a := h.key e c
  refine ⟨v.cpu,?_,?_,status,?_,saved,?_⟩
  · obtain ⟨fs,complete,_⟩ := run
    rw [← e.located.lookup] at complete
    change StreamFind.RISCV64.Complete _ (a.calls.lookup.actualCall + 4) s fs v.cpu at complete
    rw [← lookup_link e] at complete
    exact ⟨fs,complete⟩
  · refine ⟨u,v,rfl,rfl,entry,?_⟩
    rw [← key]; exact run
  · rw [lookup_link e]; exact pc
  · rw [← key,← h.physical]; exact mem

end Quic.PeerStream.RISCV64
