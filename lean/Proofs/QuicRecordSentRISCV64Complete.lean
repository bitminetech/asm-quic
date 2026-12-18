import Proofs.QuicRecordSentRISCV64Plan
import Proofs.QuicRecordSentRISCV64Engine

noncomputable section
namespace Quic.RecordSent.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}



theorem total (e : Loaded load a) :
    ∃ t log, Completed machine a t log ∧ plan a log := by
  have cov := coverage_checked
  obtain ⟨s,first,c,pc,flags,bound⟩ := account e cov
  have last : ∃ (es : List PTOPeriod.Event) (u : RAMMachine),
      Route engine .linuxRV a.b (children a) (accountTrace a ++ (if a.x.eliciting then recoveryTrace a es else [])) a.initial u ∧
      Control a (placed a.b (original a) a.x.after) u ∧
      u.regs.get? .PC = some (address (buffers a).entry 234) ∧ (a.x.eliciting → TimerPlan a es) ∧ es.length ≤ 390 := by
    by_cases yes : a.x.eliciting
    · rw [if_pos yes] at pc
      obtain ⟨es,t,path,d,ret,pl,lim⟩ := recover e cov yes c pc flags
      refine ⟨es,t,?_,d,ret,fun _ => pl,lim⟩
      rw [if_pos yes]
      exact first.append path
    · rw [if_neg yes] at pc
      refine ⟨[],s,?_,?_,pc,fun z => (yes z).elim,by decide⟩
      · rw [if_neg yes,List.append_nil]; exact first
      · rw [Input.after,if_neg yes]; exact c
  obtain ⟨es,u,path,ctrl,ret,pl,lim⟩ := last
  obtain ⟨t,run,done⟩ := finish e ctrl ret
  have whole := path.append (.block run (final_scope e))
  refine ⟨t,wholeTrace a es,⟨whole,done.pc,⟨done.status,?_⟩,
    done.frame.2,done.abi,budget a es bound lim⟩,es,pl,rfl⟩
  change ∀ j < a.x.extent, view (bytes a t) a.b.state j = a.x.after j
  rw [← e.input.extent]
  exact done.view.arena e.geometry

theorem verified : Equal (requirements machine) := by
  apply implements (m := machine) plan deterministic
  · intro l a h
    exact ⟨h.geometry,h.input⟩
  · intro l a h
    exact total h
  · intro l a es l' d fs h k p q eq pub
    exact paired p q eq pub

theorem linux_equal : LinuxExpected := verified

end Quic.RecordSent.RISCV64
