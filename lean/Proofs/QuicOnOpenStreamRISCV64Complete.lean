import Proofs.QuicOnOpenStreamRISCV64Cost
import Proofs.QuicOnOpenStreamRISCV64Engine

noncomputable section
namespace Quic.OnOpenStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem conclude (e : Loaded load a) (d : Decision a s) :
    ∃ t, Route engine .linuxRV a.b (children a) (ending a.b a.x) s t ∧
      cost (ending a.b a.x) ≤ 46 + AssignIDs.workBound a.x.streams ∧ Finishing a t := by
  rcases d with ⟨no,c,pc⟩ | ⟨pc,c,word,i,h⟩
  · obtain ⟨t,route,bound,next⟩ := notify e no c pc
    have limit := notification_bound (a := a) bound
    simp only [ending,no,e.input.capacity]
    rcases next with ⟨short,fin⟩ | k
    · rw [if_neg short,List.append_nil]
      exact ⟨t,route,by omega,fin⟩
    · obtain ⟨r,run,fin⟩ := publish e no k
      rw [if_pos k.room]
      exact ⟨r,route.append (.block run (publish_scope e k.room)),
        by rw [cost_append,cost_steps];omega,fin⟩
  · obtain ⟨t,route,bound,fin⟩ := successful e c pc word h
    simp only [ending,h.opened]
    exact ⟨t,route,success_bound (a := a) (i := i) bound,fin⟩

theorem total (e : Loaded load a) : ∃ t log, Completed machine a t log ∧ plan a log := by
  obtain ⟨s,es,lookup,init,create,d⟩ := prepare e
  obtain ⟨v,route,bound,fin⟩ := conclude e d
  obtain ⟨t,path,done,same⟩ := restore_exit e fin.held fin.pc fin.status
  have whole := (init.append route).append (.block path (return_scope e))
  refine ⟨t,_,⟨whole,done.pc,⟨done.status,?_,?_⟩,done.frame.2,
    done.abi,complete_bound lookup create bound⟩,es,lookup,rfl⟩
  · change a.x.ArenaAfter (view (bytes a t) a.b.state)
    rw [same]
    exact fin.state
  · change Mirror a.x.capacity (view (bytes a t) a.b.actions) a.x.actionsAfter
    rw [same]
    exact fin.actions

theorem verified : Equal (requirements machine) := by
  apply implements (m := machine) plan deterministic
  · intro l a h
    exact ⟨h.geometry,h.input⟩
  · intro l a h
    exact total h
  · intro l a es l' d fs h k p q eq pub
    exact paired h k p q eq pub

theorem linux_equal : LinuxExpected := verified

end Quic.OnOpenStream.RISCV64
