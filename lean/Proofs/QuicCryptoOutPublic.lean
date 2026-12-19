import Proofs.QuicCryptoOutHeap
import Proofs.QuicCryptoOutWords
import Proofs.QuicHeapAllocPublic

namespace Quic.CryptoOut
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

structure HeapMatch {m t : Bytes} {size extent : Nat}
    (a : Heap m size) (b : Heap t extent) : Prop where
  start : a.start = b.start
  top : a.top = b.top
  lists : a.freeList = b.freeList


variable {m t : Bytes} {size extent : Nat} {a : Heap m size} {b : Heap t extent}

attribute [local irreducible] readLE select orders

theorem HeapMatch.choice (h : HeapMatch a b) (n : Nat) :
    choiceInfo m n = choiceInfo t n := by
  have sz := a.size.trans ((congrArg blockBytes h.top).trans b.size.symm)
  have start := a.startWord.trans (h.start.trans b.startWord.symm)
  have heads (j) (hj : j ∈ orders) :
      readLE m (headField j) 8 = readLE t (headField j) 8 := by
    rw [a.heads _ (mem_orders.mp hj).2,b.heads _ (mem_orders.mp hj).2,h.lists]
  have pick : select m (readLE m heapSizeField 8) n =
      select t (readLE t heapSizeField 8) n := by
    rw [sz,HeapAlloc.Registered.select_congr heads]
  have mapped := List.map_inj_left.mpr heads
  unfold choiceInfo
  dsimp only
  rw [← pick,← start,← sz,mapped]
  cases chosen : select m (readLE m heapSizeField 8) n with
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

theorem Public.choice {x y : Input} (h : Public x y) :
    choiceInfo x.arena room = choiceInfo y.arena room := by
  obtain ⟨u,v,start,top,lists⟩ := h.allocator
  exact HeapMatch.choice (a := u.heap) (b := v.heap) ⟨start,top,lists⟩ room

end Quic.CryptoOut
