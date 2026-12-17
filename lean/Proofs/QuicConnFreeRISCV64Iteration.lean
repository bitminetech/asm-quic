import Proofs.QuicConnFreeRISCV64Resume
import Proofs.QuicConnFreeRISCV64Test
import Expected.QuicConnFreeRISCV64Complete
import Proofs.QuicHeapFreeRISCV64
import Proofs.RISCV64Resident
import Proofs.QuicConnFreeRISCV64Fetch

noncomputable section
namespace Quic.ConnFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.ConnFree.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}
variable {m : Bytes} {off i : Nat}
open Quic.StreamFree (shape)
open Quic.HeapAlloc (Heap)

theorem repeat_loop (e : Loaded load a) (c : Control a m s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 214)) (idx : HasWord s 18 (BitVec.ofNat 64 i))
    (regs : LoopRegs a s) (small : i < 2^64) :
    ∃ t, Runs a (again (buffers a)) s t ∧ Ready a (.loop i) m t := by
  have p := c.atPC e (off := 214) pc
  obtain ⟨step,done⟩ := one_jal e p (by decide) (dest := 178) (-36) rfl
    (pc_relative _ _ rfl) (by decide)
  refine ⟨_,?_,c.transport done.frame rfl ?_ ?_ ?_,?_,?_,small,?_,?_⟩
  · simp only [observe,e.width] at step
    unfold again; rw [e.entry]; exact step
  · exact jump_keeps c.sp (by decide) (by decide)
  · exact jump_keeps c.state (by decide) (by decide)
  · exact jump_keeps c.conn (by decide) (by decide)
  · unfold position; rw [e.entry]; exact done.pc
  · exact jump_keeps idx (by decide) (by decide)
  · exact jump_keeps regs.1 (by decide) (by decide)
  · exact jump_keeps regs.2 (by decide) (by decide)

theorem stream_iteration (e : Loaded load a) {item : Member} {ss : List Member} {out : Bytes}
    {heap : Heap m (buffers a).extent} {final : Heap out (buffers a).extent}
    (r : Ready a (.loop item.index) m s)
    (input : StreamFree.Input (focus a.input.layout item ss) heap item.tx item.rx)
    (remove : Removed a.input.layout item ss heap final) :
    ∃ t, Runs a (trace (publicKey a.input) (.stream item ss (shape heap))) s t ∧
      Ready a (.loop (first ss)) out t ∧
      NestedBound .linuxRV (buffers a) a.input.layout (.stream item ss (shape heap)) := by
  have links := input.directory.links
  change StreamFree.Links _ _ _ (item.index :: ss.map Member.index) at links
  cases links with
  | cons _ ok _ _ tail =>
    have valid : item.index < a.input.layout.streams := ok
    have bound : a.input.layout.streams ≤ 1048576 := input.directory.bounds.streamBound
    have live : item.index ≠ Quic.HeapAlloc.noBlock := by unfold Quic.HeapAlloc.noBlock; omega
    have next : readLE m (a.input.layout.base.next item.index) 8 = first ss := tail.front_eq
    have small : first ss < 2^64 := by rw [← next]; exact Quic.StreamDropRx.readLE_bound _ _ _
    obtain ⟨u,r0,c,idx,kept,pc⟩ := stream_test e r
    rw [if_neg live] at pc
    obtain ⟨v,r1,ctl,ret,word,kept1⟩ := get_slot e c pc input.directory.header.streamTable valid idx kept
    obtain ⟨w,r2,read⟩ := read_next e ctl ret word valid kept1 next
    obtain ⟨x,r3,h,link,regs,pos⟩ := dispatch e read valid
    obtain ⟨res,layout,tx,rx,shapeEq,view⟩ := h.resources e input pos
    have matchChild : Matches a (invoked a x res) item ss heap :=
      ⟨h.attach e res,layout,tx,rx,shapeEq,view⟩
    obtain ⟨y,r4,done,scope,length⟩ := matchChild.call e remove
    obtain ⟨post,address,index,kept2⟩ := h.resume e done link regs
    obtain ⟨t,r5,ready⟩ := repeat_loop e post address index kept2 small
    have call := r2.append r3
    rw [List.take_append_drop] at call
    have beginPath := r0.append r1
    rw [← List.append_assoc] at beginPath
    exact ⟨t,((beginPath.append call).append r4).append r5,ready,scope,length⟩

end Quic.ConnFree.RISCV64
