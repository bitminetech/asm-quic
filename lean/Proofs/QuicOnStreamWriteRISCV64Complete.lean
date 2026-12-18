import Proofs.QuicOnStreamWriteRISCV64Body
import Proofs.QuicOnStreamWriteRISCV64Engine

noncomputable section
namespace Quic.OnStreamWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


attribute [local irreducible] readLE Input.count Input.Result Input.offset prefixLog finalLog
  placed fuel endingBound cost ending

theorem total (e : Loaded load a) :
    ∃ t log, Completed machine a t log ∧ plan a log := by
  obtain ⟨s,es,first,lookup,c,pc,slot,active⟩ := prepare e
  obtain ⟨u,tail,out,path,last,bound,res,held,next⟩ := conclude e c pc slot active
  obtain ⟨t,run,done⟩ := finish e held next
  have whole := (first.append path).append (.block run (final_scope e))
  refine ⟨t,_,⟨whole,done.pc,⟨done.status,out,res,?_⟩,
    done.frame.2,done.abi,?_⟩,es,tail,lookup,last,rfl⟩
  · change ∀ j < a.x.extent, view (bytes a t) a.b.state j = out j
    rw [← e.input.extent]
    exact done.view.arena e.geometry
  · change cost ((prefixLog a.b a.x es ++ tail) ++ (finalLog a.b).map Observation.step) ≤ fuel a.x
    have initial := prefix_bound lookup
    have final := final_bound a
    rw [cost_append,cost_append,fuel]
    unfold endingBound at bound
    omega

theorem verified : Equal (requirements machine) := by
  apply implements (m := machine) plan deterministic
  · intro l a h
    exact ⟨h.geometry,h.input⟩
  · intro l a h
    exact total h
  · intro l a es l' d fs h k p q eq pub
    exact paired p q eq pub

theorem linux_equal : LinuxExpected := verified

end Quic.OnStreamWrite.RISCV64
