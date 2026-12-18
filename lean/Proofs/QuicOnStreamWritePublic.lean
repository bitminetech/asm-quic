import Proofs.QuicOnStreamWriteUniqueResult
import Proofs.QuicOnStreamWriteResetInput

namespace Quic.OnStreamWrite.Registered
open Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.RecordGone.Registered (same_partition)

variable {x y : Input} {p : Profile} {b : Buffers}
attribute [local irreducible] readLE
set_option maxHeartbeats 700000

theorem Public.ignored (h : Public x y) : x.Ignored ↔ y.Ignored := by
  by_cases nz : x.offset = 0
  · simp [Input.Ignored,nz,← h.offset]
  simp only [Input.Ignored,h.offset,h.count,h.send nz,h.reset nz]

theorem Public.fits (h : Public x y) (nz : x.offset ≠ 0) : x.Fits ↔ y.Fits := by
  simp only [Input.Fits,h.written nz,h.base nz,h.limit nz,h.count]

theorem Public.allocator (h : Public x y) (nz : x.offset ≠ 0) (p : Profile) (b : Buffers) :
    pick x = pick y ∧ allocKey p b x = allocKey p b y ∧ x.chunk = y.chunk := by
  obtain ⟨a,c,start,top,_,lists⟩ := h.heap nz
  have size := a.size.trans ((congrArg blockBytes top).trans c.size.symm)
  have base := a.startWord.trans (start.trans c.startWord.symm)
  have heads (j) (hj : j ∈ orders) :
      readLE x.arena (headField j) 8 = readLE y.arena (headField j) 8 := by
    rw [a.heads _ (mem_orders.mp hj).2,c.heads _ (mem_orders.mp hj).2,lists]
  have selected : pick x = pick y := by
    rw [pick,pick,size,h.count,HeapAlloc.Registered.select_congr heads]
  have linked := List.map_inj_left.mpr heads
  refine ⟨selected,?_,?_⟩
  · unfold allocKey
    rw [← selected,← base,size,h.count,linked]
    cases chosen : pick x with
    | none => rfl
    | some tuple =>
      obtain ⟨want,order,d⟩ := tuple
      unfold pick at chosen
      rw [a.size] at chosen
      have choice := Carve.choose (h := a) chosen
      have first : (a.freeList order)[0]? = some d := by rw [choice.head]; rfl
      have second : (c.freeList order)[0]? = some d := by rw [← lists];exact first
      have ll := (a.links order 0 d first).1
      have rr := (c.links order 0 d second).1
      rw [← start,← lists] at rr
      simp only [a.startWord,Option.map_some,ll,rr]
  · unfold Input.chunk Input.allocation result
    unfold pick at selected
    rw [selected,base]
    split <;> rfl

theorem Public.reset_key (h : Public x y) (p : Profile) (b : Buffers)
    (vx : Valid x) (vy : Valid y) (nz : x.offset ≠ 0) (ny : y.offset ≠ 0) :
    resetKey p b x vx nz = resetKey p b y vy ny := by
  obtain ⟨a,c,start,top,parts,lists⟩ := h.heap nz
  let q := resetHeap vx nz
  let r := resetHeap vy ny
  have left : q.start = a.start := q.startWord.symm.trans a.startWord
  have right : c.start = r.start := c.startWord.symm.trans r.startWord
  have order : q.top = r.top := by
    apply (Nat.pow_right_inj (by decide : 1 < 2)).mp
    exact (q.size.symm.trans a.size).trans ((congrArg blockBytes top).trans (c.size.symm.trans r.size))
  have members : (fun i => i ∈ q.blocks) = (fun i => i ∈ r.blocks) := by
    funext i
    exact propext ⟨fun hit => same_partition c r ((parts _).mp (same_partition q a hit)),
      fun hit => same_partition a q ((parts _).mpr (same_partition r c hit))⟩
  have links := (lists_agree q a).trans (lists.trans (lists_agree c r))
  have loc : x.slot = y.slot := congrArg BitVec.toNat h.offset
  simp only [resetKey,loc,h.tx nz,h.rx nz,h.reset nz,h.receive nz,
    show (resetHeap vx nz).start = (resetHeap vy ny).start from left.trans (start.trans right),
    show (resetHeap vx nz).top = (resetHeap vy ny).top from order]
  unfold q r at members links
  rw [members,links]

end Quic.OnStreamWrite.Registered
