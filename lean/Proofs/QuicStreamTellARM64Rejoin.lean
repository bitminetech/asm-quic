import Proofs.QuicStreamTellARM64FreeSetup
import Proofs.QuicStreamTellRetained

namespace Quic.StreamTell.ARM64
open Quic.Baseline Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : Arm64.State} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load os.profile} {n count : Nat}

def rejoinLog (b : Buffers) : List Event :=
  [⟨b.entry+472,4,[]⟩]

theorem rejoinScope (e : Loaded l a) : Scoped os.profile a.b (rejoinLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 472)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem rejoin (e : Loaded l a) (act : Active a s 472) :
    ∃ t, Path engine os.profile a.b (rejoinLog a.b) s t ∧
      Active a t receivePC ∧ (bytes t.mem) = (bytes s.mem) := by
  have p0 : s.pc = a.b.entry+472 := act.pc
  have path := at_inst472 e act.frame act.live p0
  have addr : s.pc+(-232) = a.b.entry+240 := by rw [p0,BitVec.add_assoc];rfl
  have eq : inst472 s = {s with pc := a.b.entry+240} := by unfold inst472;rw [addr]
  rw [eq] at path
  exact ⟨_,path,⟨act.frame,rfl,act.sp,act.arena,act.actions,act.stream,act.connection,
    act.freed,act.live,act.vectors,act.platform⟩,rfl⟩

abbrev receiveChildren (a : Invocation os) (inner : Load os.profile) (rest : Children Arm64.State) :=
  dataChildren a inner (heapChildren a rest)

theorem includeHeap (rest : Children Arm64.State) {zs : HeapLog}
    (run : Route engine os.profile a.b (heapChildren a rest) (heapLog a rest zs) s t) :
    Route engine os.profile a.b (receiveChildren a inner rest)
      (injectLog (fun x => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr x))))) (heapLog a rest zs)) s t := by
  apply run.inject
  intro k log pos
  simp only [heapLog,List.mem_cons,List.not_mem_nil,or_false,false_or] at pos
  rcases pos with h|h <;> cases h
  exact ⟨fun _ _ => Iff.rfl,fun _ _ _ h => h⟩

end Quic.StreamTell.ARM64
