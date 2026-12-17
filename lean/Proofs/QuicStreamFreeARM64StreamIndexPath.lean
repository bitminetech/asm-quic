import Proofs.QuicStreamFreeARM64StreamIndex
import Proofs.QuicStreamIndexARM64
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

def indexEvent (_ : Address) (x : Quic.StreamIndex.Registered.TraceEvent) : Event :=
  ⟨x.1,4,
    (x.2.1.toList.map fun r => (.read,r)) ++ (x.2.2.toList.map fun r => (.write,r))⟩

theorem index_seen (s : State) (base : Address) (i : Fin Quic.StreamIndex.ARM64.words.length)
    (pc : s.pc = base + BitVec.ofNat 64 (4*i.val)) :
    indexEvent base (Quic.Rd8.ARM64.observe s (Quic.StreamIndex.ARM64.instructions[i.val]'i.isLt)) = observation .index base s := by
  have hi : i.val < 10 := i.isLt
  simp only [observation,pc,site_offset (by omega : 4*i.val < 2^64),Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
  obtain ⟨d,hd⟩ := i
  have options : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by change d < 10 at hi; omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [indexEvent,lookupEvent,Quic.Rd8.ARM64.observe,Quic.StreamIndex.ARM64.instructions,reg,Quic.HeapFree.ARM64.reg]

theorem index_steps (e : Loaded load a) {es : List Quic.StreamIndex.Registered.TraceEvent}
    (run : Quic.StreamIndex.ARM64.Recorded a.calls.index.actualEntry s es t)
    (head : ∀ event rest, es = event :: rest → event.1 = a.calls.index.actualEntry → check a .index s)
    (tail : ∀ event ∈ es.tail, event.1 ≠ a.calls.index.actualEntry) :
    Runs a (es.map (indexEvent a.calls.index.actualEntry)) s t := by
  induction run with
  | done => exact .nil _
  | @next s t es i pc live fetch rest ih =>
    have small : i.val < 10 := i.isLt
    have length := (sizes os (buffers a)).index
    have mem := e.geometry.site .index (d := 4 * i.val) (by omega)
    change ((buffers a).index os.profile).Contains
      (a.calls.index.actualEntry + BitVec.ofNat 64 (4 * i.val)) at mem
    rw [← pc] at mem
    refine .cons (part := .index) rfl mem
      ⟨.exec live fetch, index_seen s _ i pc⟩ ?_ (ih ?_ ?_)
    · intro entry
      exact head _ _ rfl entry entry
    · intro event xs eq same
      subst es
      exact False.elim (tail event List.mem_cons_self same)
    · intro event mem
      exact tail event (List.mem_of_mem_tail mem)

end Quic.StreamFree.ARM64
