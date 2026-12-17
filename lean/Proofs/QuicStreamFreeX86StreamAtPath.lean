import Proofs.QuicStreamFreeX86StreamAt
import Proofs.QuicStreamAtX86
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

def slotWidth (n : Nat) : Nat :=
  ((Quic.StreamAt.Registered.fetchSites .linuxX86).lookup n).getD 0

def slotEvent (base : Address) (x : Quic.StreamAt.Registered.TraceEvent) : Event :=
  ⟨x.1,slotWidth (x.1 - base).toNat,
    (x.2.1.toList.map fun r => (.read,r)) ++ (x.2.2.toList.map fun r => (.write,r))⟩

theorem slot_seen (s : Cpu) (base : Address) (n : Nat) (i : Instr)
    (site : n ∈ (Quic.StreamAt.Registered.fetchSites .linuxX86).map Prod.fst)
    (pc : s.rip = base + BitVec.ofNat 64 n)
    (decoded : Quic.StreamAt.X86_64.decode ((Quic.StreamAt.Registered.image .linuxX86).drop n) = some i) :
    slotEvent base (Quic.StreamAt.X86_64.observe s i) = observe s i := by
  have bound : ∀ d ∈ (Quic.StreamAt.Registered.fetchSites .linuxX86).map Prod.fst, d < 24 := by decide
  have small := bound n site
  have off : (s.rip - base).toNat = n := by rw [pc,site_offset (by omega)]
  unfold slotEvent
  rw [show (Quic.StreamAt.X86_64.observe s i).1 = s.rip by rfl,off]
  change n ∈ [0, 3, 7, 11, 15, 18, 21, 23] at site
  simp only [List.mem_cons,List.not_mem_nil,or_false] at site
  rcases site with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change some (⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩ : Instr) = some i at decoded
    cases Option.some.inj decoded
    rfl
  · change some (⟨.lea .q .rcx {base := some .rax, index := some .rax, scale := .s4}, 4⟩ : Instr) = some i at decoded
    cases Option.some.inj decoded
    rfl
  · change some (⟨.lea .q .rax {base := some .rax, index := some .rcx, scale := .s2}, 4⟩ : Instr) = some i at decoded
    cases Option.some.inj decoded
    rfl
  · change some (⟨.shift .shl .q (.reg .rax) (.imm8 5), 4⟩ : Instr) = some i at decoded
    cases Option.some.inj decoded
    rfl
  · change some (⟨.bin .add .q (.reg .rax) (.mem {base := some .rdi}), 3⟩ : Instr) = some i at decoded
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

theorem slot_steps (e : Loaded load a) {es : List Quic.StreamAt.Registered.TraceEvent}
    (run : Quic.StreamAt.X86_64.Recorded a.calls.slot.actualEntry s es t)
    (head : ∀ event rest, es = event :: rest → event.1 = a.calls.slot.actualEntry → check a .slot s)
    (tail : ∀ event ∈ es.tail, event.1 ≠ a.calls.slot.actualEntry) :
    Runs a (es.map (slotEvent a.calls.slot.actualEntry)) s t := by
  induction run with
  | done => exact .nil _
  | @next s t es i d site pc decoded live fetch rest ih =>
    have small : ∀ j ∈ (Quic.StreamAt.Registered.fetchSites .linuxX86).map Prod.fst, j < 24 := by decide
    have limit := small d site
    have length := (sizes os (buffers a)).slot
    have mem := e.geometry.site .slot (d := d) (by omega)
    change ((buffers a).slot os.profile).Contains
      (a.calls.slot.actualEntry + BitVec.ofNat 64 d) at mem
    rw [← pc] at mem
    refine .cons (part := .slot) rfl mem
      ⟨live,i,fetch,slot_seen s _ d i site pc decoded,rfl⟩ ?_ (ih ?_ ?_)
    · intro entry
      exact head _ _ rfl entry entry
    · intro event xs eq same
      subst es
      exact False.elim (tail event List.mem_cons_self same)
    · intro event mem
      exact tail event (List.mem_of_mem_tail mem)

end Quic.StreamFree.X86_64
