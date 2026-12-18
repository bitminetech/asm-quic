import Proofs.QuicSegmentAddPending
import Expected.QuicSegmentAddPublic
import Proofs.QuicHeapAllocPublic

namespace Quic.SegmentAdd
open Quic.HeapAlloc Quic.HeapAlloc.Carve
set_option maxHeartbeats 800000

structure ChoiceInfo where
  start : Nat
  size : Nat
  heads : List Nat
  next : Option Nat
  pick : Option (Nat × Nat × Nat)

def choiceInfo (m : Bytes) (len : Nat) : ChoiceInfo :=
  let start := readLE m heapOffsetField 8
  let size := readLE m heapSizeField 8
  let pick := select m size len
  ⟨start,size,orders.map (fun k => readLE m (headField k) 8),
    pick.map (fun (_,_,off) => readLE m (start + off + 8) 8),pick⟩

def ChoiceInfo.key (k : ChoiceInfo) (b : HeapAlloc.Registered.Buffers) (len : Nat) :
    HeapAlloc.Registered.Public := ⟨b,len,k.start,k.size,k.heads,k.next⟩

variable {x y : Input} {m t : Bytes} {size extent : Nat} {a : Heap m size} {b : Heap t extent}
    {g : Gap} {ns : List Nat} {pos link base want order : Nat}

attribute [local irreducible] readLE select orders

theorem HeapMatch.choice (h : HeapMatch a b) (g : Gap) :
    choiceInfo m g.requested = choiceInfo t g.requested ∧ g.freshNode m = g.freshNode t := by
  have sz := a.size.trans ((congrArg blockBytes h.top).trans b.size.symm)
  have start := a.startWord.trans (h.start.trans b.startWord.symm)
  have heads (j) (hj : j ∈ orders) :
      readLE m (headField j) 8 = readLE t (headField j) 8 := by
    rw [a.heads _ (mem_orders.mp hj).2,b.heads _ (mem_orders.mp hj).2,h.lists]
  have pick : select m (readLE m heapSizeField 8) g.requested =
      select t (readLE t heapSizeField 8) g.requested := by
    rw [sz,HeapAlloc.Registered.select_congr heads]
  constructor
  · have mapped := List.map_inj_left.mpr heads
    unfold choiceInfo
    dsimp only
    rw [← pick,← start,← sz,mapped]
    cases chosen : select m (readLE m heapSizeField 8) g.requested with
    | none => rfl
    | some tuple =>
      obtain ⟨w,k,d⟩ := tuple
      rw [a.size] at chosen
      have ch := choose (h := a) chosen
      have first : (a.freeList k)[0]? = some d := by rw [ch.head];rfl
      have second : (b.freeList k)[0]? = some d := by rw [← h.lists];exact first
      have ll := (a.links k 0 d first).1
      have rr := (b.links k 0 d second).1
      rw [← h.start,← h.lists] at rr
      simp only [a.startWord,Option.map_some,ll,rr]
  · unfold Gap.freshNode result
    rw [pick,start]
    split <;> rfl

theorem HeapMatch.insert
    (c : Cursor x m g.start g.link ns) (d : Cursor y t g.start g.link ns)
    (h : HeapMatch c.heap d.heap)
    (p : Pending x ns g) (q : Pending y ns g) (sx : x.size ≤ 2^64) (sy : y.size ≤ 2^64)
    (pick : select m (blockBytes c.heap.top) g.requested = some (want,order,base))
    (pick' : select t (blockBytes d.heap.top) g.requested = some (want,order,base)) :
    HeapMatch (c.insert p sx pick).heap (d.insert q sy pick').heap := by
  refine ⟨h.start,h.top,?_⟩
  change updated c.heap base want order = updated d.heap base want order
  funext j
  unfold updated
  rw [h.lists]

end Quic.SegmentAdd
