import Proofs.QuicStreamFreeARM64StreamAt
import Proofs.QuicStreamAtARM64
import Proofs.QuicStreamFreeARM64Fetch
import Proofs.QuicStreamFreeARM64Bound
import Proofs.QuicStreamAdvanceARM64Memory
import Proofs.QuicStreamFreeFence

namespace Quic.StreamFree.ARM64

open Arm64
open Quic.Baseline Quic.StreamFree.Registered
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def slotEvent (_ : Address) (x : Quic.StreamAt.Registered.TraceEvent) : Event :=
  ⟨x.1,4,
    (x.2.1.toList.map fun r => (.read,r)) ++ (x.2.2.toList.map fun r => (.write,r))⟩

theorem slot_seen (s : State) (base : Address) (i : Fin Quic.StreamAt.ARM64.words.length)
    (pc : s.pc = base + BitVec.ofNat 64 (4*i.val)) :
    slotEvent base (Quic.Rd8.ARM64.observe s (Quic.StreamAt.ARM64.instructions[i.val]'i.isLt)) = observation .slot base s := by
  have hi : i.val < 8 := i.isLt
  simp only [observation,pc,site_offset (by omega : 4*i.val < 2^64),Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
  obtain ⟨d,hd⟩ := i
  have options : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by change d < 8 at hi; omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [slotEvent,lookupEvent,Quic.Rd8.ARM64.observe,Quic.StreamAt.ARM64.instructions,reg,Quic.HeapFree.ARM64.reg]

theorem slot_steps (e : Loaded load a) {es : List Quic.StreamAt.Registered.TraceEvent}
    (run : Quic.StreamAt.ARM64.Recorded a.calls.slot.actualEntry s es t)
    (head : ∀ event rest, es = event :: rest → event.1 = a.calls.slot.actualEntry → check a .slot s)
    (tail : ∀ event ∈ es.tail, event.1 ≠ a.calls.slot.actualEntry) :
    Runs a (es.map (slotEvent a.calls.slot.actualEntry)) s t := by
  induction run with
  | done => exact .nil _
  | @next s t es i pc live fetch rest ih =>
    have small : i.val < 8 := i.isLt
    have length := (sizes os (buffers a)).slot
    have mem := e.geometry.site .slot (d := 4 * i.val) (by omega)
    change ((buffers a).slot os.profile).Contains
      (a.calls.slot.actualEntry + BitVec.ofNat 64 (4 * i.val)) at mem
    rw [← pc] at mem
    refine .cons (part := .slot) rfl mem
      ⟨.exec live fetch, slot_seen s _ i pc⟩ ?_ (ih ?_ ?_)
    · intro entry
      exact head _ _ rfl entry entry
    · intro event xs eq same
      subst es
      exact False.elim (tail event List.mem_cons_self same)
    · intro event mem
      exact tail event (List.mem_of_mem_tail mem)

end Quic.StreamFree.ARM64
