import Proofs.QuicOnClientHelloDeferred
import Proofs.QuicOnClientHelloX86HeaderCost

namespace Quic.OnClientHello.X86_64
open X86
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.TPRead (Wire)

structure ScanAt (a : Invocation os) (s : Cpu) (off : Nat) (q : Offers) (mark : Address) : Prop where
  exit : ExitAt a s off
  outside : Unpublished os.profile a.b (bytes a.initial.mem) (bytes s.mem)
  deferred : Deferred a.b (bytes s.mem) q mark
  conn : s.regs.rbx = a.b.connection
  limit : s.regs.r13 = a.b.stop
  work : s.regs.r14 = a.b.work
  tls : s.regs.rbp = a.b.tls
  base : s.regs.r15 = a.b.stateBase
  key : wordAt (bytes s.mem) (cell os.profile a.b 8) = chosenKey a.b q
  group : wordAt (bytes s.mem) (cell os.profile a.b 24) = chosenGroup q
  flags : wordAt (bytes s.mem) (cell os.profile a.b 0) = indicators q
  direction : s.flags.df = false
  params : ∀ xs, q.params = some xs →
    wordAt (bytes s.mem) (cell os.profile a.b 80) = mark ∧
    wordAt (bytes s.mem) (cell os.profile a.b 88) = endOf mark xs

structure LoopAt (a : Invocation os) (s : Cpu) (off : Nat) (cur : Address) (xs : Wire)
    (q : Offers) (mark : Address) : Prop where
  scan : ScanAt a s off q mark
  input : Span a.b (bytes s.mem) cur xs
  cursor : s.regs.r12 = cur

variable {q : Offers} {mark cur : Address} {xs : Wire}

theorem Reloaded.scan {origin : Cpu} {n prev : Nat} {k : Field}
    (h : Reloaded a k origin s cur n) (e : Loaded l a)
    (start : ScanAt a origin prev q mark) :
    ScanAt a s (wordOffset k + 80) q mark := by
  have same := h.reply.changed.kept
  refine ⟨h.exit start.exit,start.outside.trans same,start.deferred.preserved e.geometry same,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (h.kept .rbx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans start.conn
  · exact (h.kept .r13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans start.limit
  · exact (h.kept .r14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans start.work
  · exact (h.kept .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans start.tls
  · exact (h.kept .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans start.base
  · rw [h.reply.changed.word 8 (by cases os <;> decide) (by cases os <;> decide)]
    exact start.key
  · rw [h.reply.changed.word 24 (by cases os <;> decide) (by cases os <;> decide)]
    exact start.group
  · rw [h.reply.changed.word 0 (by cases os <;> decide) (by cases os <;> decide)]
    exact start.flags
  · exact (congrArg Prod.fst h.ambient).trans start.direction
  · intro data eq
    rw [h.reply.changed.word 80 (by cases os <;> decide) (by cases os <;> decide),
        h.reply.changed.word 88 (by cases os <;> decide) (by cases os <;> decide)]
    exact start.params _ eq

def setupLog (b : Buffers) : List Event :=
  [⟨b.entry+820,3,[]⟩]

theorem setupScope (e : Loaded l a) : Scoped os.profile a.b (setupLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 820)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem setup (e : Loaded l a) (c : Children Cpu) {values : List Nat}
    (h : PrefixAt a s cur (cipherMask 0 values) xs 820) :
    ∃ t, Route engine os.profile a.b c ((setupLog a.b).map Observation.step) s t ∧
      LoopAt a t 823 cur xs (initialOffers values) a.b.start := by
  have p0 : s.rip = a.b.entry + 820 := h.exit.pc
  have r := at_inst820 e h.exit.frame h.exit.live p0
  have path : Path engine os.profile a.b (setupLog a.b) s (inst820 s) := by
    simpa [observe,p0,setupLog] using r
  have done : (inst820 s).rip = a.b.entry + 823 := by
    change s.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  refine ⟨_,.block path (setupScope e),⟨⟨h.exit.frame,h.exit.live,done,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
    fun v ok _ => h.outside v ok,?_,h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,by rw [initialMask];exact h.flags,h.direction,?_⟩,h.tail,h.next⟩
  all_goals intro data eq;contradiction

end Quic.OnClientHello.X86_64
