import Proofs.QuicConnTellRetire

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

theorem finalVisit (e : Transit first current (FlowEdit b.layout) keep s.released)
    (src : StreamFree.Directory b.layout initial first.start)
    (v : CreditView b.layout m s) (run : FinalChanges b tx q s m dst)
    (away : ∀ addr ∈ tx, ¬ keep addr) (safe : ∀ x ∈ s.queue, ¬ keep x.block)
    (live : s.freed = false) : Nonempty (Visited b.layout first dst keep tx (finalSize q s)) := by
  obtain ⟨mid,out,more,notices,last⟩ := run
  have w := (Window.ofDirectory (h := first) src).move e
  obtain ⟨k,step,view,seq⟩ := noticeState (h := current) (keep := keep) notices w v
  have next := e.extra step.slot
  rw [← seq] at next
  have queue := notices.queueLive
  have active := queue.2.trans live
  rw [notices.result]
  split
  · rename_i yes
    rw [if_pos yes] at last
    rw [← queue.1] at safe
    exact closingVisit next src view last away safe active
  · rename_i no
    rw [if_neg no] at last
    subst dst
    exact retainedVisit next src view active

theorem flowVisit (src : StreamFree.Directory b.layout m current.start)
    (v : CreditView b.layout m s) (run : FlowChanges b tx q s m dst)
    (away : ∀ addr ∈ tx, ¬ keep addr) (live : QueueLive current keep s.queue)
    (active : s.freed = false) (new : s.released = []) :
    Nonempty (Visited b.layout current dst keep tx (receive q s s.queue)) := by
  obtain ⟨mid,out,more,receiveStep,last⟩ := run
  obtain ⟨k,rs,seq,step,view,safe⟩ := receiveState receiveStep (Window.ofDirectory (h := current) src) v live
  rw [new,List.nil_append] at seq
  subst rs
  have still := receiveStep.queueLive.2.trans active
  rw [receiveStep.result]
  split
  · rename_i yes
    rw [if_pos yes] at last
    exact finalVisit step src view last away safe still
  · rename_i no
    rw [if_neg no] at last
    subst dst
    exact retainedVisit step src view still

theorem arenaVisit (src : StreamFree.Directory b.layout m current.start)
    (v : CreditView b.layout m s) (run : ArenaEffect b tx q s m dst)
    (away : ∀ addr ∈ tx, ¬ keep addr) (live : QueueLive current keep s.queue)
    (active : s.freed = false) (new : s.released = []) :
    Nonempty (Visited b.layout current dst keep tx (reference q s)) := by
  unfold ArenaEffect at run
  rw [reference]
  split
  · rename_i yes
    rw [if_pos yes] at run
    exact flowVisit src v run away live active new
  · rename_i no
    rw [if_neg no] at run
    have unchanged (eq : dst = m) : Nonempty (Visited b.layout current dst keep tx s) := by
      subst dst
      exact retainedVisit (h := current) (k := current) (by rw [new];exact .refl _) src v active
    split
    · rename_i blocked
      rw [if_pos (Or.inl blocked)] at run
      exact unchanged run
    · rename_i ready
      split
      · rename_i small
        rw [if_pos (Or.inr small)] at run
        exact unchanged run
      · rename_i room
        rw [if_neg (fun h => h.elim ready room)] at run
        obtain ⟨mid,eq,flow⟩ := run
        have w := Window.ofDirectory (h := current) src
        have one := ((Edits.refl current (SlotEdit b.layout) (fun _ => True)).stream w (d := 48)
          (by decide) (by decide) (StreamTell.flags s &&& ~~~2)).view eq
        have step := one.transit
        have head := step.slot
        obtain ⟨after⟩ := flowVisit (current := one.heap)
          (s := StreamTell.setFlags (StreamTell.append s (.opened q.connection q.tag)) (StreamTell.flags s &&& ~~~2))
          (head.directory src)
          ((v.slots w step).change rfl rfl rfl) flow away (live.pass step) active new
        exact after.prepend (head.widen (fun _ h => h) (fun _ _ => trivial))

end Quic.ConnTell.Registered
