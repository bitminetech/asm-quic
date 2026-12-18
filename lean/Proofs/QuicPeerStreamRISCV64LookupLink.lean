import Expected.QuicPeerStreamRISCV64LookupLease
import Proofs.QuicPeerStreamRISCV64Issue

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

theorem Looking.linked (e : Loaded load a) (grant : LookupLease a) (c : Looking a s) :
    StreamFind.Registered.LoadedCall .linuxRV a.calls.lookup (a.calls.lookup.actualCall + 4)
      (fun v => mappedBytes (mapping a s) v 1)
      (fun v n => OrdinaryRead (mapping a s) s v n (.InstructionFetch ())) := by
  rw [← lookup_link e]
  apply lookupBinding e.geometry e.located e.link e.incoming.1
  · intro i hi
    have hit : Executable .linuxRV a.b (a.b.entry + BitVec.ofNat 64 i) :=
      ⟨_,List.mem_cons_self,e.geometry.site hi⟩
    have frozen := c.frame.1.ram _ (e.protectedCode _ (.inl hit))
    change mappedRead a.physical s _ = _
    rw [← e.wrapper i hi]
    unfold mappedRead
    rw [frozen]
  · intro v n _ exactSite
    rcases exactSite with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [lookupCall e.located e.link e.incoming.1]
      have fetch := e.wrapperFetch _ c.frame.1.platform 68 (by decide)
      apply (fetch.word _).1
      rw [word_aligned_of_toNat,decide_eq_true_eq]
      have align := e.alignment
      rw [← e.entry] at align
      unfold buffers at align
      simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
    · exact grant.resume _ c.frame.1.platform

end Quic.PeerStream.RISCV64
