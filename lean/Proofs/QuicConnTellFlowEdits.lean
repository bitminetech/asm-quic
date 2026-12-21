import Proofs.QuicConnTellCredit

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

theorem Window.bound (w : Window l h.start) : l.conn+2184 ≤ n := by
  have := w.middle
  have := w.table
  have := w.high
  have := h.containsHeap
  omega

theorem CreditView.change (v : CreditView l m s) (conn : out.credit.connection = s.credit.connection)
    (done : out.peerDone = s.peerDone) (limit : out.peerMax = s.peerMax) :
    CreditView l m out := by
  exact ⟨by rw [conn];exact v.consumed,by rw [conn];exact v.max,by rw [conn];exact v.flags,
    by rw [done];exact v.done,by rw [limit];exact v.limit⟩

theorem Transit.slot (e : Transit h k (SlotEdit l) keep rs) : Transit h k (FlowEdit l) keep rs :=
  e.widen (fun _ hit => .inl hit) (fun _ hit => hit)

theorem CreditView.slots (v : CreditView l m s) (w : Window l h.start)
    (e : Transit h k (SlotEdit l) keep rs) : CreditView l t s := by
  have := w.middle
  have := w.table
  apply v.transit w e
  unfold SlotEdit
  intros
  omega

theorem Edits.stream (e : Edits h (SlotEdit l) keep t) (w : Window l h.start)
    {d : Nat} (lo : 32 ≤ d) (hi : d+8 ≤ 352) (v : BitVec 64) :
    Edits h (SlotEdit l) keep (put t (l.stream+d) v) := by
  have := w.low
  have := w.middle
  have := w.table
  have := w.high
  exact e.word v (by omega) (by omega) (by unfold SlotEdit;intros;omega)

theorem flowStream (e : Edits h (FlowEdit l) keep t) (w : Window l h.start)
    {d : Nat} (lo : 32 ≤ d) (hi : d+8 ≤ 352) (v : BitVec 64) :
    Edits h (FlowEdit l) keep (put t (l.stream+d) v) := by
  have := w.low
  have := w.middle
  have := w.table
  have := w.high
  exact e.word v (by omega) (by omega) (fun _ _ _ => .inl (by unfold SlotEdit;omega))

theorem flowConn (e : Edits h (FlowEdit l) keep t) (w : Window l h.start)
    {d : Nat} (ok : d = 72 ∨ (2128 ≤ d ∧ d+8 ≤ 2184)) (v : BitVec 64) :
    Edits h (FlowEdit l) keep (put t (l.conn+d) v) := by
  have := w.low
  have := w.middle
  have := w.table
  have := w.high
  exact e.word v (by omega) (by omega) (fun _ _ _ => .inr (by omega))

theorem consumeEdits (w : Window l h.start) (s : State) (amount : Nat) :
    Edits h (FlowEdit l) keep (consume l m s amount) :=
  flowConn (flowStream (.refl h _ _) w (d := 312) (by decide) (by decide) _)
    w (d := 2144) (by decide) _

theorem finishEdits (w : Window l h.start) (q : StreamTell.Request) (s : State) :
    Edits h (FlowEdit l) keep (finishArena l q s m) := by
  let u := afterCredit q s
  have a := flowStream (.refl h (FlowEdit l) keep) w (d := 336) (by decide) (by decide)
    u.credit.stream.advertised
  have b := flowStream a w (d := 48) (by decide) (by decide) u.credit.stream.flags
  have c := flowConn b w (d := 2128) (by decide) u.credit.connection.advertised
  have d := flowConn c w (d := 72) (by decide) u.credit.connection.flags
  simp only [finishArena]
  split
  · have e := flowConn d w (d := 2176) (by decide) (BitVec.ofNat 64 (s.peerDone+1))
    split
    · exact flowConn (flowConn e w (d := 2168) (by decide) _) w (d := 72) (by decide) _
    · exact e
  · exact d

structure QueueLive (h : Heap m n) (keep : Nat → Prop) (xs : List Segment) : Prop where
  separate : (xs.map Segment.block).Nodup
  away : ∀ x ∈ xs, ¬ keep x.block
  owned : ∀ x ∈ xs, ∃ a, allocatedBlock h x.block = some a ∧
    headerBytes+24+x.data.length ≤ blockBytes a.order

theorem QueueLive.pass (live : QueueLive h keep xs) (e : Transit h k edit (fun _ => True) rs) :
    QueueLive k keep xs := by
  refine ⟨live.separate,live.away,?_⟩
  intro y hy
  obtain ⟨a,pick,size⟩ := live.owned y hy
  exact ⟨a,e.pick _ _ trivial pick,size⟩

theorem QueueLive.tail (live : QueueLive h keep (x::xs))
    (e : Transit h k edit (fun i => i ≠ x.block) rs) : QueueLive k keep xs := by
  have nd := live.separate
  rw [List.map_cons,List.nodup_cons] at nd
  refine ⟨nd.2,fun y mem => live.away y (.tail _ mem),?_⟩
  intro y hy
  obtain ⟨a,pick,size⟩ := live.owned y (.tail _ hy)
  exact ⟨a,e.pick _ _ (fun bad => nd.1 (bad ▸ List.mem_map_of_mem hy)) pick,size⟩

theorem partialEdits (live : QueueLive h keep (x::xs)) (s : State) (amount : Nat)
    (w : Window l h.start) :
    let first := consumeEdits (keep := fun _ => True) w s amount
    Edits first.heap (SlotEdit l) keep (keepSuffix l m s x amount) := by
  intro first
  obtain ⟨a,pick,size⟩ := live.owned x List.mem_cons_self
  intro i hi safe
  have miss : ¬ (x.block ≤ i ∧ i < x.block+24+x.data.length) := by
    rintro ⟨lo,high⟩
    exact safe (.inr ⟨x.block,a,pick,live.away x List.mem_cons_self,lo,by omega⟩)
  simp only [keepSuffix,put,Write.apply]
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]

end Quic.ConnTell.Registered
