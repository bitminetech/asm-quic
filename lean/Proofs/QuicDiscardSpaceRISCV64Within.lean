import Proofs.QuicDiscardSpaceRISCV64Safe
import Proofs.QuicDiscardSpaceGeometry

noncomputable section
namespace Quic.DiscardSpace.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



variable {z : Deployment l a} {k : BufferKind}
open Quic.HeapAlloc (Heap)
structure Within (a : Invocation) (z : Deployment l a) (s : RAMMachine) (xs : History)
    (t : RAMMachine) (n : Nat) : Prop where
  walk : Walk a z s xs t
  limit : count xs ≤ n

namespace Within
variable {xs ys : History} {m n : Nat} {u : RAMMachine}

theorem cat (x : Within a z s xs t m) (y : Within a z t ys u n) :
    Within a z s (xs ++ ys) u (m+n) := by
  refine ⟨.join x.walk y.walk,?_⟩
  simpa only [count,List.map_append,List.sum_append] using Nat.add_le_add x.limit y.limit

theorem raise (x : Within a z s xs t m) (le : m ≤ n) : Within a z s xs t n :=
  ⟨x.walk,Nat.le_trans x.limit le⟩

theorem localBlock (z : Deployment l a) {es : List Event} (run : Steps (buffers a).entry es s t)
    (scope : Fits .linuxRV (buffers a) es n) : Within a z s [.block es] t n := by
  exact ⟨.block ⟨run,scope.safe⟩,by simpa only [count,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,Piece.count,Nat.add_zero] using scope.bound⟩

end Within

theorem FreeStart.location (h : FreeStart a k s) (e : Loaded l a) :
    place a z (some k.site) s := by
  change s.regs.get? .PC = some (z.calls.load k.site).actualEntry ∧
    linkOf s = some (continuation (z.calls.load k.site))
  rw [destination (bound_calls e _),continuation_eq (bound_calls e _)]
  exact ⟨h.pc,h.link⟩

theorem lookup_scope (e : Loaded l a) (h : SpaceStart a s)
    (run : SpaceRun a (z.calls.load .space) s (pnTrace a) t) :
    Within a z s [.space (pnTrace a)] t 7 := by
  refine ⟨.space (h.toLaunched.location e) run,?_⟩
  simpa only [count,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Piece.count,Nat.add_zero]
    using (run.evidence e h).2.2.1

def ReleaseShown (a : Invocation) (d : Children l) (k : BufferKind)
    (shape : Topology) (off : Nat) (es : List Event) :=
  ∃ s, ∃ h : FreeStart a k s, ∃ heap : Heap (arena a s) (buffers a).extent,
    topology heap = shape ∧ freePayload a s = off ∧ ValidPayload heap (freePayload a s) ∧
    es = h.trace d heap

def releaseLog (a : Invocation) (k : BufferKind) (es : List Event) : History :=
  [.block (freeSetup (buffers a) (pn a) k ++ [callEvent (buffers a) k.site]),.release k es]

theorem ReleaseRun.within (r : Ready l a z) {shape : Topology} {off : Nat}
    (path : ReleaseRun a z.calls k s t shape off) :
    ∃ es, ReleaseShown a z.calls k shape off es ∧ Within a z s (releaseLog a k es) t 2405 := by
  obtain ⟨b,setup,h,heap,key,handle,valid,w⟩ := path
  have safe : Fits .linuxRV (buffers a)
      (freeSetup (buffers a) (pn a) k ++ [callEvent (buffers a) k.site]) 5 := by
    cases k
    · exact check_send r.loaded
    · exact check_receive r.loaded
  have first := Within.localBlock z setup.1 safe
  have last : Within a z b [.release k (h.trace z.calls heap)] t 2400 := by
    refine ⟨.release (h.location r.loaded) w.run ?_,?_⟩
    · rintro v ⟨xs,step⟩
      exact (FreeEffect.unique h r.loaded r.free valid w step).2.symm
    · simpa only [count,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Piece.count,Nat.add_zero]
        using w.bound
  exact ⟨_,⟨b,h,heap,key,handle,valid,rfl⟩,first.cat last⟩

def timerSource (a : Invocation) :=
  (DropSpaceRecords.run (mark (arena a a.initial) (req a)) (requestBytes (bytes a a.initial) (buffers a))).1

def TimerShown (a : Invocation) (z : Deployment l a) (es : List TimerEvent) :=
  ∃ (s t : RAMMachine) (h : TimerStart a s) (e : Loaded l a) (m : Bytes),
    TimerBytes (req a) m (timerSource a) ∧
    View (buffers a) (arena a s) (clear m (req a)) ∧ TimerResult h e z.timer (clear m (req a)) es t

def leadLog (a : Invocation) : History := [.block (beforeSpace (buffers a)),.space (pnTrace a)]

def fullLog (a : Invocation) (z : Deployment l a) (tx rx : List Event) (es : List TimerEvent) : History :=
  leadLog a ++ [.block (beforeRecords a),.records (recordTrace a z.calls)] ++
    releaseLog a .send tx ++ releaseLog a .receive rx ++
    [.block (beforeTimer a),.timer es,.block (returnTrace (buffers a))]

inductive Shown (a : Invocation) (z : Deployment l a) : History → Prop where
  | already (was : repeated a = true) :
    Shown a z (leadLog a ++ [.block (afterSpace a ++ returnTrace (buffers a))])
  | fresh {tx rx es next} (live : repeated a = false)
      (step : Transition (topology a.input.heap) (send (arena a a.initial) (req a)) next)
      (first : ReleaseShown a z.calls .send (topology a.input.heap) (send (arena a a.initial) (req a)) tx)
      (second : ReleaseShown a z.calls .receive next (receive (arena a a.initial) (req a)) rx)
      (timer : TimerShown a z es) : Shown a z (fullLog a z tx rx es)

end Quic.DiscardSpace.Machine.RISCV64
