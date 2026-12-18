import Proofs.QuicPeerStreamRISCV64History
import Expected.QuicPeerStreamRISCV64Machine
import Proofs.QuicPeerStreamBaseline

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

theorem total (e : Loaded load a) (lease : LookupLease a) (grant : CreateLease a) :
    ∃ t es, Completed machine a t es ∧ es = history a := by
  obtain ⟨t,m,path,bound,done,same,code,offset⟩ := finished e lease grant
  refine ⟨t,history a,⟨path,done.pc,
    ⟨done.status,same,?_,?_,validActual a.input same⟩,
    done.frame.2,done.abi,bound⟩,rfl⟩
  · unfold outputWord
    rw [Nat.add_zero]
    exact code
  · unfold wordAt at offset
    rw [e.geometry.answerWords.2.2.1] at offset
    exact offset

theorem verified : Equal (requirements machine) := by
  apply implements (m := machine) (fun a es => es = history a) deterministic
  · intro l a h
    exact ⟨h.1.geometry,h.2.2.heap⟩
  · intro l a h
    exact total h.1 h.2.1 h.2.2
  · intro l a es l' d fs _ _ x y pub
    exact x.trans ((history_public pub).trans y.symm)

theorem linux_equal : LinuxExpected := verified

end Quic.PeerStream.RISCV64
