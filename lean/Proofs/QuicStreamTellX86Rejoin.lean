import Proofs.QuicStreamTellX86FreeSetup
import Proofs.QuicStreamTellRetained

namespace Quic.StreamTell.X86_64
open X86
open Quic.Baseline Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : Cpu} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load os.profile} {n count : Nat}

def rejoinLog (b : Buffers) : List Event :=
  [⟨b.entry+485,5,[]⟩]

theorem rejoinScope (e : Loaded l a) : Scoped os.profile a.b (rejoinLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 485)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem rejoin (e : Loaded l a) (act : Active a s 485) :
    ∃ t, Path engine os.profile a.b (rejoinLog a.b) s t ∧
      Active a t receivePC ∧ (bytes t.mem) = (bytes s.mem) := by
  have p0 : s.rip = a.b.entry+485 := act.pc
  have r0 := at_inst485 e act.frame act.live p0
  change Path engine os.profile a.b [⟨s.rip,5,[]⟩] s (inst485 s) at r0
  have canon : canonical (a.b.entry+220) = true :=
    (e.executable _ (e.geometry.site (d := 220) (by rw [size os];decide))).2
  have addr : s.rip+5+(-270) = a.b.entry+220 := by rw [p0];simp only [BitVec.add_assoc];rfl
  rw [inst485,addr,Cpu.setRipChecked,if_pos canon,p0] at r0
  exact ⟨_,r0,⟨act.frame,rfl,act.sp,act.arena,act.actions,act.stream,act.connection,
    act.live,act.direction,act.ambient⟩,rfl⟩

abbrev receiveChildren (a : Invocation os) (inner : Load os.profile) (rest : Children Cpu) :=
  dataChildren a inner (heapChildren a rest)

theorem includeHeap (rest : Children Cpu) {zs : HeapLog}
    (run : Route engine os.profile a.b (heapChildren a rest) (heapLog a rest zs) s t) :
    Route engine os.profile a.b (receiveChildren a inner rest)
      (injectLog (fun x => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr x))))) (heapLog a rest zs)) s t := by
  apply run.inject
  intro k log pos
  simp only [heapLog,List.mem_cons,List.not_mem_nil,or_false,false_or] at pos
  rcases pos with h|h <;> cases h
  exact ⟨fun _ _ => Iff.rfl,fun _ _ _ h => h⟩

end Quic.StreamTell.X86_64
