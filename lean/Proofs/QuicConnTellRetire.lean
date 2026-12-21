import Proofs.QuicConnTellDirectory

namespace Quic.ConnTell.Registered
open Quic.HeapAlloc
open Quic.HeapFree (allocatedBlock)
open Quic.StreamTell (State Segment takeData retain)
open Quic.StreamTell.Registered (Matches put consume dropHead keepSuffix afterCredit
  willRelease beforeRelease finishArena ReceiveChanges NoticeChanges)
open Quic.StreamDropRx (heapAfterRelease viewHeap)

set_option maxHeartbeats 3000000
set_option maxRecDepth 40000

variable {m t u : Bytes} {n start : Nat} {l : StreamFree.Layout}
    {h : Heap m n} {k : Heap t n} {keep edit : Nat → Prop}
    {s out : State} {q : StreamTell.Request} {rs : List Nat} {more : Bool}
    {x : Segment} {xs : List Segment}

open Quic.StreamTell.Registered (Buffers Retired Closing FinalChanges FlowChanges ArenaEffect
  finishResult queueBefore liveBefore)
open Quic.StreamTell (finish finalSize receive reference)
variable {b : Buffers} {tx : List Nat} {initial dst : Bytes} {first : Heap initial b.extent}
    {current : Heap m b.extent}

theorem releasesBefore (q : StreamTell.Request) (s : State) :
    (beforeRelease q s).released = s.released := by
  simp only [beforeRelease,StreamTell.replenish,afterCredit]
  split <;> first | rfl | split <;> rfl

theorem Transit.extra {y : Heap u n} (e : Transit h k edit keep rs) (next : Transit k y edit keep []) :
    Transit h y edit keep rs := by
  simpa only [List.append_nil] using e.thenStep next

theorem retirement (e : Transit first current (FlowEdit b.layout) keep s.released)
    (src : StreamFree.Directory b.layout initial first.start)
    (v : CreditView b.layout m (beforeRelease q s))
    (ret : Retired b m dst tx s.queue)
    (away : ∀ addr ∈ tx, ¬ keep addr) (safe : ∀ x ∈ s.queue, ¬ keep x.block) :
    Nonempty (Visited b.layout first dst keep tx {beforeRelease q s with freed := true}) := by
  obtain ⟨actual,final,start,last,given,input,result⟩ := ret
  have step := e.extra (Transit.view current given start)
  have w := Window.ofDirectory (h := given) input.directory
  have credit := v.view (w.bound (h := given)) start
  have distinct : ∀ addr ∈ tx ++ s.queue.map Segment.block, ¬ keep addr := by
    intro addr mem
    rcases List.mem_append.mp mem with send|recv
    · exact away _ send
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp recv
    exact safe x hx
  obtain ⟨out,run,ok⟩ := result.reference
  obtain ⟨k,release⟩ := retiredTransit (h := given) input.directory run distinct
  let y := viewHeap k (actual := dst) (fun i hi => (last i hi).trans (ok i hi))
  have update := release.extra (Transit.view k y (fun i hi => (last i hi).trans (ok i hi)))
  have finishCredit := credit.retired w update
  have info := result.directory.view (h := given) input.directory last
  have bounds : StreamFree.Bounds b.layout y.start := by
    rw [update.start];exact input.directory.bounds
  refine ⟨⟨y,?_,⟨bounds,info.header,info.unique,info.links⟩,finishCredit.change rfl rfl rfl⟩⟩
  simp only [releasedBlocks,releasesBefore,queueBefore,if_true]
  exact (step.widen (more := VisitEdit b.layout) (fewer := keep) (fun _ h => .inl h) (fun _ h => h)).thenStep
    (update.widen (fun _ h => .inr h) (fun _ h => h))

theorem closingVisit (e : Transit first current (FlowEdit b.layout) keep s.released)
    (src : StreamFree.Directory b.layout initial first.start)
    (v : CreditView b.layout m s) (run : Closing b tx q s m dst)
    (away : ∀ addr ∈ tx, ¬ keep addr) (safe : ∀ x ∈ s.queue, ¬ keep x.block)
    (live : s.freed = false) : Nonempty (Visited b.layout first dst keep tx (finish q s)) := by
  have w := (Window.ofDirectory (h := first) src).move e
  have wrote := finishEdits (h := current) (keep := keep) w q s
  have credit := v.finished w q
  rw [finishResult]
  simp only [Closing] at run
  split
  · rename_i yes
    rw [if_pos yes] at run
    obtain ⟨mid,eq,ret⟩ := run
    have placed := wrote.view eq
    exact retirement (e.extra placed.transit) src (credit.view (w.bound (h := current)) eq) ret away safe
  · rename_i no
    rw [if_neg no] at run
    have final := e.extra (wrote.view run).transit
    have eq := releasesBefore q s
    rw [← eq] at final
    exact retainedVisit final src (credit.view (w.bound (h := current)) run)
      ((liveBefore q s).trans live)

end Quic.ConnTell.Registered
