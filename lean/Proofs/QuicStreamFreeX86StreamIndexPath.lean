import Proofs.QuicStreamFreeX86StreamIndex
import Proofs.QuicStreamIndexX86
import Proofs.QuicStreamFreeX86Fetch
import Proofs.QuicStreamFreeX86Bound
import Proofs.QuicStreamAdvanceX86Memory
import Proofs.QuicStreamFreeFence

namespace Quic.StreamFree.X86_64

open X86
open Quic.Baseline Quic.StreamFree.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def indexWidth (n : Nat) : Nat :=
  ((Quic.StreamIndex.Registered.fetchSites .linuxX86).lookup n).getD 0

def indexEvent (base : Address) (x : Quic.StreamIndex.Registered.TraceEvent) : Event :=
  ⟨x.1,indexWidth (x.1 - base).toNat,
    (x.2.1.toList.map fun r => (.read,r)) ++ (x.2.2.toList.map fun r => (.write,r))⟩

theorem index_seen (s : Cpu) (base : Address) (n : Nat) (i : Instr)
    (site : n ∈ (Quic.StreamIndex.Registered.fetchSites .linuxX86).map Prod.fst)
    (pc : s.rip = base + BitVec.ofNat 64 n)
    (decoded : Quic.StreamIndex.X86_64.decode ((Quic.StreamIndex.Registered.image .linuxX86).drop n) = some i) :
    indexEvent base (Quic.StreamIndex.X86_64.observe s i) = observe s i := by
  have bound : ∀ d ∈ (Quic.StreamIndex.Registered.fetchSites .linuxX86).map Prod.fst, d < 23 := by decide
  have small := bound n site
  have off : (s.rip - base).toNat = n := by rw [pc,site_offset (by omega)]
  unfold indexEvent
  rw [show (Quic.StreamIndex.X86_64.observe s i).1 = s.rip by rfl,off]
  change n ∈ [0, 3, 6, 13, 17, 20, 22] at site
  simp only [List.mem_cons,List.not_mem_nil,or_false] at site
  rcases site with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change some (⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩ : Instr) = some i at decoded
    cases Option.some.inj decoded
    rfl
  · change some (⟨.bin .sub .q (.reg .rax) (.mem {base := some .rdi}), 3⟩ : Instr) = some i at decoded
    cases Option.some.inj decoded
    rfl
  · change some (⟨.imulr .q .rax (.reg .rax) (some 762601), 7⟩ : Instr) = some i at decoded
    cases Option.some.inj decoded
    rfl
  · change some (⟨.shift .shr .q (.reg .rax) (.imm8 28), 4⟩ : Instr) = some i at decoded
    cases Option.some.inj decoded
    rfl
  · change some (⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩ : Instr) = some i at decoded
    cases Option.some.inj decoded
    rfl
  · change some (⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ : Instr) = some i at decoded
    cases Option.some.inj decoded
    rfl
  · change some (⟨.ret, 1⟩ : Instr) = some i at decoded
    cases Option.some.inj decoded
    rfl

theorem index_steps (e : Loaded load a) {es : List Quic.StreamIndex.Registered.TraceEvent}
    (run : Quic.StreamIndex.X86_64.Recorded a.calls.index.actualEntry s es t)
    (head : ∀ event rest, es = event :: rest → event.1 = a.calls.index.actualEntry → check a .index s)
    (tail : ∀ event ∈ es.tail, event.1 ≠ a.calls.index.actualEntry) :
    Runs a (es.map (indexEvent a.calls.index.actualEntry)) s t := by
  induction run with
  | done => exact .nil _
  | @next s t es i d site pc decoded live fetch rest ih =>
    have small : ∀ j ∈ (Quic.StreamIndex.Registered.fetchSites .linuxX86).map Prod.fst, j < 23 := by decide
    have limit := small d site
    have length := (sizes os (buffers a)).index
    have mem := e.geometry.site .index (d := d) (by omega)
    change ((buffers a).index os.profile).Contains
      (a.calls.index.actualEntry + BitVec.ofNat 64 d) at mem
    rw [← pc] at mem
    refine .cons (part := .index) rfl mem
      ⟨live,i,fetch,index_seen s _ d i site pc decoded,rfl⟩ ?_ (ih ?_ ?_)
    · intro entry
      exact head _ _ rfl entry entry
    · intro event xs eq same
      subst es
      exact False.elim (tail event List.mem_cons_self same)
    · intro event mem
      exact tail event (List.mem_of_mem_tail mem)

end Quic.StreamFree.X86_64
