import Proofs.QuicDiscardSpaceX86Safe
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)



variable {z : Deployment l a} {k : BufferKind}
open Quic.HeapAlloc (Heap)
structure Within (a : Invocation os) (z : Deployment l a) (s : Cpu) (xs : History)
    (t : Cpu) (n : Nat) : Prop where
  walk : Walk a z s xs t
  limit : count xs ≤ n

namespace Within
variable {xs ys : History} {m n : Nat} {u : Cpu}

theorem cat (x : Within a z s xs t m) (y : Within a z t ys u n) :
    Within a z s (xs ++ ys) u (m+n) := by
  refine ⟨.join x.walk y.walk,?_⟩
  simpa only [count,List.map_append,List.sum_append] using Nat.add_le_add x.limit y.limit

theorem raise (x : Within a z s xs t m) (le : m ≤ n) : Within a z s xs t n :=
  ⟨x.walk,Nat.le_trans x.limit le⟩

theorem localBlock (z : Deployment l a) {es : List Event} (run : Steps (buffers a).entry es s t)
    (scope : Fits os.profile (buffers a) es n) : Within a z s [.block es] t n := by
  exact ⟨.block ⟨run,scope.safe⟩,by simpa only [count,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,Piece.count,Nat.add_zero] using scope.bound⟩

end Within

theorem lookup_scope (e : Loaded l a) (h : SpaceStart a s)
    (run : SpaceRun (z.calls.load .space) s (pnTrace a) t) :
    Within a z s [.space (pnTrace a)] t 7 := by
  refine ⟨.space (h.toLaunched.location e) run,?_⟩
  simpa only [count,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Piece.count,Nat.add_zero]
    using (run.evidence e h).2.2.1

def ReleaseShown (a : Invocation os) (d : Children l) (k : BufferKind)
    (shape : Topology) (off : Nat) (es : List Event) :=
  ∃ s, ∃ h : FreeStart a k s, ∃ heap : Heap (arena a s) (buffers a).extent,
    topology heap = shape ∧ freePayload a s = off ∧ ValidPayload heap (freePayload a s) ∧
    es = h.trace d heap

def releaseLog (a : Invocation os) (k : BufferKind) (es : List Event) : History :=
  [.block (freeSetup (buffers a) (pn a) k ++ [callEvent (buffers a) k.site]),.release k es]

theorem ReleaseRun.within (r : Ready l a z) {shape : Topology} {off : Nat}
    (path : ReleaseRun a z.calls k s t shape off) :
    ∃ es, ReleaseShown a z.calls k shape off es ∧ Within a z s (releaseLog a k es) t 2405 := by
  obtain ⟨b,setup,h,heap,key,handle,valid,w⟩ := path
  have safe : Fits os.profile (buffers a)
      (freeSetup (buffers a) (pn a) k ++ [callEvent (buffers a) k.site]) 5 := by
    cases k
    · exact check_send r.loaded
    · exact check_receive r.loaded
  have first := Within.localBlock z setup.1 safe
  have last : Within a z b [.release k (h.trace z.calls heap)] t 2400 := by
    refine ⟨.release (h.toLaunched.location r.loaded) w.run ?_,?_⟩
    · rintro v ⟨xs,step⟩
      exact (FreeEffect.unique h r.loaded r.free valid w step).2.symm
    · simpa only [count,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Piece.count,Nat.add_zero]
        using w.bound
  exact ⟨_,⟨b,h,heap,key,handle,valid,rfl⟩,first.cat last⟩

def timerSource (a : Invocation os) :=
  (DropSpaceRecords.run (mark (arena a a.initial) (req a)) (requestBytes (bytes a.initial.mem) (buffers a))).1

def TimerShown (a : Invocation os) (z : Deployment l a) (es : List TimerEvent) :=
  ∃ (s t : Cpu) (h : TimerStart a s) (e : Loaded l a) (m : Bytes),
    TimerBytes (req a) m (timerSource a) ∧
    View (buffers a) (arena a s) (clear m (req a)) ∧ TimerResult h e z.timer (clear m (req a)) es t

def leadLog (a : Invocation os) : History := [.block (beforeSpace (buffers a)),.space (pnTrace a)]

def fullLog (a : Invocation os) (z : Deployment l a) (tx rx : List Event) (es : List TimerEvent) : History :=
  leadLog a ++ [.block (beforeRecords a),.records (recordTrace a z.calls)] ++
    releaseLog a .send tx ++ releaseLog a .receive rx ++
    [.block (beforeTimer a),.timer es,.block (returnTrace (buffers a))]

inductive Shown (a : Invocation os) (z : Deployment l a) : History → Prop where
  | already (was : repeated a = true) :
    Shown a z (leadLog a ++ [.block (afterSpace a ++ returnTrace (buffers a))])
  | fresh {tx rx es next} (live : repeated a = false)
      (step : Transition (topology a.input.heap) (send (arena a a.initial) (req a)) next)
      (first : ReleaseShown a z.calls .send (topology a.input.heap) (send (arena a a.initial) (req a)) tx)
      (second : ReleaseShown a z.calls .receive next (receive (arena a a.initial) (req a)) rx)
      (timer : TimerShown a z es) : Shown a z (fullLog a z tx rx es)

end Quic.DiscardSpace.Machine.X86_64
