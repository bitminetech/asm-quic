import Proofs.QuicOnEEDeferred
import Proofs.QuicOnEEARM64Mismatch

namespace Quic.OnEE.ARM64
open Quic.Baseline Quic.OnEE.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.TPRead (Wire)

structure ScanAt (a : Invocation os) (s : Arm64.State) (off : Nat) (q : Pending) (mark : Address) : Prop where
  exit : ExitAt a s off
  outside : Unpublished os.profile a.b (bytes a.initial.mem) (bytes s.mem)
  deferred : Deferred a.b (bytes s.mem) q mark
  conn : reg s 19 = a.b.connection
  limit : reg s 22 = a.b.stop
  work : reg s 28 = a.b.work
  flags : reg s 23 = indicators q
  params : ∀ xs, q.params = some xs →
    reg s 26 = mark ∧
    reg s 20 = (endOf mark xs)

structure LoopAt (a : Invocation os) (s : Arm64.State) (off : Nat) (cur : Address) (xs : Wire)
    (q : Pending) (mark : Address) : Prop where
  scan : ScanAt a s off q mark
  input : Span a.b (bytes s.mem) cur xs
  cursor : reg s 21 = cur

variable {q : Pending} {mark cur : Address} {xs : Wire}

theorem Reloaded.scan {origin : Arm64.State} {n prev : Nat} {k : Field}
    (h : Reloaded a k origin s cur n) (e : Loaded l a)
    (start : ScanAt a origin prev q mark) :
    ScanAt a s (wordOffset k + 60) q mark := by
  have same := h.reply.changed.kept
  refine ⟨h.exit start.exit,start.outside.trans same,start.deferred.preserved e.geometry same,
    ?_,?_,?_,?_,?_⟩
  · exact (h.kept 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans start.conn
  · exact (h.kept 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans start.limit
  · exact (h.kept 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans start.work
  · exact (h.kept 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans start.flags
  · intro data eq
    obtain ⟨lo,hi⟩ := start.params _ eq
    exact ⟨(h.kept 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans lo,
      (h.kept 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hi⟩

def setupLog (b : Buffers) : List Event :=
  [⟨b.entry+128,4,[]⟩]

theorem setupScope (e : Loaded l a) : Scoped os.profile a.b (setupLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 128)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem setup (e : Loaded l a) (c : Children Arm64.State) (h : BlockAt a s xs 128) :
    ∃ t, Route engine os.profile a.b c ((setupLog a.b).map Observation.step) s t ∧
      LoopAt a t 132 (a.b.start+2) xs {} a.b.start := by
  have p0 : s.pc = a.b.entry + 128 := h.exit.pc
  have r := at_inst128 e h.exit.frame h.exit.live p0
  have path : Path engine os.profile a.b (setupLog a.b) s (inst128 s) := by
    exact r
  have done : (inst128 s).pc = a.b.entry + 132 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  refine ⟨_,.block path (setupScope e),⟨⟨h.exit.frame,h.exit.live,done,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
    fun v ok _ => h.outside v ok,?_,h.conn,h.limit,h.work,h.flags,?_⟩,h.tail,h.next⟩
  all_goals intro data eq;contradiction

end Quic.OnEE.ARM64
