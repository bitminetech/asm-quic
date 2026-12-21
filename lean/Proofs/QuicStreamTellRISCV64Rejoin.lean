import Proofs.QuicStreamTellRISCV64FreeSetup
import Proofs.QuicStreamTellRetained

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : RAMMachine} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load .linuxRV} {n count : Nat}

def rejoinLog (b : Buffers) : List Event :=
  [⟨address b.entry 370,fetchWidth (address b.entry 370) 370,[]⟩]

theorem rejoinScope (e : Loaded l a) : Scoped .linuxRV a.b (rejoinLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 370)
    (by change 370 + _ ≤ 900;have := (fw 370).2;omega) (fw 370).1 noAccess) ?_
  exact .empty

theorem rejoin (e : Loaded l a) (act : Active l a s 370) :
    ∃ t, Path engine .linuxRV a.b (rejoinLog a.b) s t ∧
      Active l a t receivePC ∧ (bytes a t) = (bytes a s) := by
  obtain ⟨mv,atEnd⟩ := one_jal e (dest := 190) act.atSite (by decide +kernel)
    (inst370 s (e.controls _ act.atSite.frame).2.1) (-180) rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have path := mv.path
  have log : [observe (address l.actualEntry 370) 370 s] = rejoinLog a.b := by
    rw [← e.located.entry];rfl
  rw [log] at path
  exact ⟨_,path,⟨atEnd,jump_keeps act.sp (by decide) (by decide),
    jump_keeps act.arena (by decide) (by decide),
    jump_keeps act.actions (by decide) (by decide),
    jump_keeps act.stream (by decide) (by decide),
    jump_keeps act.connection (by decide) (by decide),
    jump_keeps act.freed (by decide) (by decide)⟩,rfl⟩


abbrev receiveChildren (a : Invocation) (inner : Load .linuxRV) (rest : Children RAMMachine) :=
  dataChildren a inner (heapChildren a rest)

theorem includeHeap (rest : Children RAMMachine) {zs : HeapLog}
    (run : Route engine .linuxRV a.b (heapChildren a rest) (heapLog a rest zs) s t) :
    Route engine .linuxRV a.b (receiveChildren a inner rest)
      (injectLog (fun x => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr x))))) (heapLog a rest zs)) s t := by
  apply run.inject
  intro k log pos
  simp only [heapLog,List.mem_cons,List.not_mem_nil,or_false,false_or] at pos
  rcases pos with h|h <;> cases h
  exact ⟨fun _ _ => Iff.rfl,fun _ _ _ h => h⟩

end Quic.StreamTell.RISCV64
