import Proofs.QuicSegmentAddPublic

namespace Quic.SegmentAdd
open Quic.HeapAlloc Quic.HeapAlloc.Carve
set_option maxHeartbeats 800000

/-- The branch on the successor start distinguishes a tie from a
strictly shorter request, even when they produce the same gap. -/
def nextStart (x : Input) : List Nat → Nat
  | [] => 0
  | n :: _ => left x.arena n

/-- Data-free description of the executed loop branches and the allocator
keys. Each ISA expands this into concrete PC, address and child events. -/
inductive Move where
  | finish
  | covered (anchor n : Nat)
  | skip (anchor pos n edge : Nat)
  | exhausted (g : Gap) (edge : Nat) (k : ChoiceInfo)
  | inserted (g : Gap) (edge : Nat) (k : ChoiceInfo) (node : Nat)

inductive Opening (x : Input) : List Nat → Gap → Prop where
  | last {pos anchor} (more : pos < x.request.stop) :
      Opening x [] ⟨anchor,0,pos,x.request.stop⟩
  | before {pos anchor n ns} (more : pos < x.request.stop) (lt : pos < left x.arena n) :
      Opening x (n :: ns) ⟨anchor,n,pos,min x.request.stop (left x.arena n)⟩

inductive Walk (x : Input) : Bytes → Nat → Nat → List Nat → List Move → Prop where
  | finish {m pos anchor ns} (done : x.request.stop ≤ pos) :
      Walk x m pos anchor ns [.finish]
  | covered {m pos anchor n ns} (more : pos < x.request.stop)
      (le : left x.arena n ≤ pos) (done : x.request.stop ≤ right x.arena n) :
      Walk x m pos anchor (n :: ns) [.covered anchor n]
  | skip {m pos anchor n ns ms} (more : pos < x.request.stop)
      (le : left x.arena n ≤ pos) (lt : right x.arena n < x.request.stop)
      (tail : Walk x m (max pos (right x.arena n)) n ns ms) :
      Walk x m pos anchor (n :: ns) (.skip anchor pos n (right x.arena n) :: ms)
  | exhausted {m ns g} (ready : Opening x ns g) (empty : g.freshNode m = 0) :
      Walk x m g.start g.link ns [.exhausted g (nextStart x ns) (choiceInfo m g.requested)]
  | inserted {m ns g ms} (ready : Opening x ns g) (success : g.freshNode m ≠ 0)
      (tail : Walk x (g.after x.request x.data m) g.stop (g.freshNode m) ns ms) :
      Walk x m g.start g.link ns (.inserted g (nextStart x ns) (choiceInfo m g.requested) (g.freshNode m) :: ms)

variable {x y : Input} {m t : Bytes} {pos anchor n : Nat} {ns : List Nat} {g : Gap}

theorem Opening.pending (o : Opening x ns g) (c : Cursor x m g.start g.link ns) :
    Pending x ns g := by
  cases o with
  | last more => exact pendingLast more
  | before more lt => exact c.pendingBefore more lt

def remaining (x : Input) (ns : List Nat) (anchor pos : Nat) :=
  ns.length + (gaps x.arena x.request.stop ns anchor pos).length

def budget (x : Input) (ns : List Nat) (anchor pos : Nat) :=
  1600 * (remaining x ns anchor pos + 1) + 8 * (x.request.stop - pos)

theorem Pending.decreases (p : Pending x ns g) (next : Nat) :
    remaining x ns next g.stop + 1 = remaining x ns g.link g.start := by
  unfold remaining
  rw [p.split next,List.length_cons,Nat.add_assoc]

theorem Cursor.decreases (c : Cursor x m pos anchor (n :: ns))
    (more : pos < x.request.stop) (le : left x.arena n ≤ pos) :
    remaining x ns n (max pos (right x.arena n)) + 1 =
      remaining x (n :: ns) anchor pos := by
  unfold remaining
  rw [c.skipGaps more le,List.length_cons]
  omega

structure Sync (x y : Input) (ns : List Nat) : Prop where
  request : x.request = y.request
  intervals : ∀ n ∈ ns, left x.arena n = left y.arena n ∧
    lengthAt x.arena n = lengthAt y.arena n

theorem Opening.sync (o : Opening x ns g) (h : Sync x y ns) : Opening y ns g := by
  cases o with
  | last more =>
    rw [h.request] at more ⊢
    exact .last more
  | @before pos anchor n ns more lt =>
    have eq := (h.intervals n List.mem_cons_self).1
    rw [h.request] at more ⊢
    rw [eq] at lt ⊢
    exact .before more lt

end Quic.SegmentAdd
