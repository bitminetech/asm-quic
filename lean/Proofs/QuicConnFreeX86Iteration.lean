import Proofs.QuicConnFreeX86Resume
import Proofs.QuicConnFreeX86Test
import Proofs.QuicConnFreeX86Fetch
import Proofs.QuicConnFreeX86Bound
import Proofs.QuicStreamAdvanceX86Memory
import Proofs.QuicConnFreeFence

namespace Quic.ConnFree.X86_64

open X86
open Quic.Baseline Quic.ConnFree.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {m : Bytes} {off i : Nat}
open Quic.StreamFree (shape)
open Quic.HeapAlloc (Heap)

theorem control_pc (c : Control a m s) (dest : Address)
    (eq : dest = (buffers a).entry + 251)
    (idx : s.regs.r12 = BitVec.ofNat 64 i)
    (small : i < 2^64) : Ready a (.loop i) m {s with rip := dest} :=
  ⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp,c.state,c.conn⟩,eq,idx,small⟩

theorem repeat_loop (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 310) (idx : s.regs.r12 = BitVec.ofNat 64 i)
    (small : i < 2^64) :
    ∃ t, Runs a (again (buffers a)) s t ∧ Ready a (.loop i) m t := by
  have p := c.atPC (off := 310) pc
  let t := opebc3 s
  have dest : s.rip + 2 + (-61) = (buffers a).entry + 251 := by
    rw [pc]
    repeat rw [BitVec.add_assoc]
    rfl
  have run := site69 e p (by rw [dest]; exact code_canonical e 251 (by decide))
  refine ⟨t,?_,control_pc c _ dest idx small⟩
  simp [observe,pc] at run
  exact run

theorem stream_iteration (e : Loaded load a) {item : Member} {ss : List Member} {out : Bytes}
    {heap : Heap m (buffers a).extent} {final : Heap out (buffers a).extent}
    (r : Ready a (.loop item.index) m s)
    (input : StreamFree.Input (focus a.input.layout item ss) heap item.tx item.rx)
    (remove : Removed a.input.layout item ss heap final) :
    ∃ t, Runs a (trace (publicKey a.input) (.stream item ss (shape heap))) s t ∧
      Ready a (.loop (first ss)) out t ∧
      NestedBound os.profile (buffers a) a.input.layout (.stream item ss (shape heap)) := by
  have links := input.directory.links
  change StreamFree.Links _ _ _ (item.index :: ss.map Member.index) at links
  cases links with
  | cons _ ok _ _ tail =>
    have valid : item.index < a.input.layout.streams := ok
    have bound : a.input.layout.streams ≤ 1048576 := input.directory.bounds.streamBound
    have live : item.index ≠ Quic.HeapAlloc.noBlock := by unfold Quic.HeapAlloc.noBlock; omega
    have next : readLE m (a.input.layout.base.next item.index) 8 = first ss := tail.front_eq
    have small : first ss < 2^64 := by rw [← next]; exact Quic.StreamDropRx.readLE_bound _ _ _
    obtain ⟨u,r0,c,idx,pc⟩ := stream_test e r
    rw [if_neg live] at pc
    obtain ⟨v,r1,ctl,ret,word⟩ := get_slot e c pc input.directory.header.streamTable valid idx
    obtain ⟨w,r2,read⟩ := read_next e ctl ret word valid next
    obtain ⟨x,r3,h,link,pos⟩ := dispatch e read valid
    obtain ⟨res,layout,tx,rx,shapeEq,view⟩ := h.resources e input pos
    have matchChild : Matches a (invoked a x res) item ss heap :=
      ⟨h.attach e res,layout,tx,rx,shapeEq,view⟩
    obtain ⟨y,r4,done,scope,length⟩ := matchChild.call e remove
    obtain ⟨post,address,index⟩ := h.resume e done link
    obtain ⟨t,r5,ready⟩ := repeat_loop e post address index small
    have call := r2.append r3
    rw [List.take_append_drop] at call
    have beginPath := r0.append r1
    rw [← List.append_assoc] at beginPath
    exact ⟨t,((beginPath.append call).append r4).append r5,ready,scope,length⟩

end Quic.ConnFree.X86_64
