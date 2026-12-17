import Proofs.QuicStreamFreeX86ConnAt
import Proofs.QuicConnAtX86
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

def connWidth (n : Nat) : Nat :=
  ((Quic.ConnAt.Registered.fetchSites .linuxX86).lookup n).getD 0

def connEvent (base : Address) (x : Quic.ConnAt.Registered.TraceEvent) : Event :=
  ⟨x.1,connWidth (x.1 - base).toNat,
    (x.2.1.toList.map fun r => (.read,r)) ++ (x.2.2.toList.map fun r => (.write,r))⟩

theorem conn_seen (s : Cpu) (base : Address) (n : Nat) (i : Instr)
    (site : n ∈ (Quic.ConnAt.Registered.fetchSites .linuxX86).map Prod.fst)
    (pc : s.rip = base + BitVec.ofNat 64 n)
    (decoded : Quic.ConnAt.X86_64.decode ((Quic.ConnAt.Registered.image .linuxX86).drop n) = some i) :
    connEvent base (Quic.ConnAt.X86_64.observe s i) = observe s i := by
  have bound : ∀ d ∈ (Quic.ConnAt.Registered.fetchSites .linuxX86).map Prod.fst, d < 19 := by decide
  have small := bound n site
  have off : (s.rip - base).toNat = n := by rw [pc,site_offset (by omega)]
  unfold connEvent
  rw [show (Quic.ConnAt.X86_64.observe s i).1 = s.rip by rfl,off]
  change n ∈ [0, 3, 10, 13, 16, 18] at site
  simp only [List.mem_cons,List.not_mem_nil,or_false] at site
  rcases site with rfl | rfl | rfl | rfl | rfl | rfl
  · change some (⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩ : Instr) = some i at decoded
    cases Option.some.inj decoded
    rfl
  · change some (⟨.imulr .q .rax (.reg .rax) (some 2520), 7⟩ : Instr) = some i at decoded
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

theorem conn_steps (e : Loaded load a) {es : List Quic.ConnAt.Registered.TraceEvent}
    (run : Quic.ConnAt.X86_64.Recorded a.calls.conn.actualEntry s es t)
    (head : ∀ event rest, es = event :: rest → event.1 = a.calls.conn.actualEntry → check a .conn s)
    (tail : ∀ event ∈ es.tail, event.1 ≠ a.calls.conn.actualEntry) :
    Runs a (es.map (connEvent a.calls.conn.actualEntry)) s t := by
  induction run with
  | done => exact .nil _
  | @next s t es i d site pc decoded live fetch rest ih =>
    have small : ∀ j ∈ (Quic.ConnAt.Registered.fetchSites .linuxX86).map Prod.fst, j < 19 := by decide
    have limit := small d site
    have length := (sizes os (buffers a)).conn
    have mem := e.geometry.site .conn (d := d) (by omega)
    change ((buffers a).conn os.profile).Contains
      (a.calls.conn.actualEntry + BitVec.ofNat 64 d) at mem
    rw [← pc] at mem
    refine .cons (part := .conn) rfl mem
      ⟨live,i,fetch,conn_seen s _ d i site pc decoded,rfl⟩ ?_ (ih ?_ ?_)
    · intro entry
      exact head _ _ rfl entry entry
    · intro event xs eq same
      subst es
      exact False.elim (tail event List.mem_cons_self same)
    · intro event mem
      exact tail event (List.mem_of_mem_tail mem)

end Quic.StreamFree.X86_64
