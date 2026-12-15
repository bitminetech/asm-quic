import Proofs.QuicStreamDropRxRISCV64Scope

noncomputable section
namespace Quic.StreamDropRx.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamDropRx.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {l : Load .linuxRV} {a : Invocation} {p : Buffers} {s t : RAMMachine} {m : Bytes}


open Quic.HeapFree.Registered (Linked Leases)
open Quic.HeapFree.RISCV64 (imageBytes siteWrite siteRead LoadedEntry)
open Quic.HeapFree (allocatedBlock after writes)
theorem releaseTrace_view {m m' : Bytes} {n : Nat} (p : Quic.HeapFree.Registered.Buffers)
    (h : Heap m n) (view : ∀ i < n, m' i = m i) (b : Block) :
    Quic.HeapFree.RISCV64.releaseTrace p (viewHeap h view) b =
      Quic.HeapFree.RISCV64.releaseTrace p h b := by
  have pinned : (viewHeap h view).top = h.top := rfl
  unfold Quic.HeapFree.RISCV64.releaseTrace
  simp only [pinned, viewCoalesce]
  rfl


open Quic.HeapFree.RISCV64 (releaseTrace)

theorem repeat_round (e : Loaded l a) (ctl : Control a s)
    (pc : s.regs.get? .PC = some (returnPC a.callee)) :
    ∃ u, Steps (buffers a).entry a.callee.actualEntry (continuedTrace (buffers a)) s u ∧
      At (a := a) l u 14 ∧ Control a u ∧ bytes a u = bytes a s := by
  have h : At (a := a) l s 46 := ⟨by rw [(actual_release e).2.2] at pc; exact pc,ctl.call⟩
  obtain ⟨run,back⟩ := one_jal (dest := 14) e h (by decide) (-32) (by rfl)
    (pc_relative _ _ (by decide +kernel)) (by decide)
  have obs : observe (address l.actualEntry 46) 46 s = event (buffers a) 46 := by
    unfold event; rw [buffer_entry e]; rfl
  rw [obs] at run
  rw [← buffer_entry e] at run back
  refine ⟨_,run,back,?_,?_⟩
  · refine ⟨back.frame,jump_keeps ctl.sp (by decide) (by decide),?_,?_⟩
    · rw [buffer_entry e]; exact ctl.memory
    · rw [buffer_entry e]; exact ctl.saved
  · rfl

theorem release_round (e : Loaded l a) {off : Nat} (k : CallReady a s off)
    (h : Heap m a.extent) (view : ∀ i < a.extent, stateBytes (bytes a s) (buffers a) i = m i)
    {b : Block} (pick : allocatedBlock h off = some b) :
    let p := buffers a
    let events := releaseTrace (traceBuffers p) h b ++ continuedTrace p
    ∃ u, Checked (CallSafe a) p.entry p.heapEntry events s u ∧
      At (a := a) l u 14 ∧ Control a u ∧
      (∀ i < a.extent, stateBytes (bytes a u) p i = after h off i) ∧
      (∀ ev ∈ events, eventAllowed .linuxRV p ev) := by
  let p := buffers a
  let q := traceBuffers p
  have agree : ∀ i < a.extent, bytes a s ((reg s .x10).toNat + i) = m i := by
    intro i hi
    rw [k.arguments.1]
    exact view i hi
  let heap := viewHeap h agree
  let child := nestedInvocation a s heap
  let arg := Quic.HeapFree.RISCV64.buffers a.callee.actualEntry child
  have argEq : arg = q := k.agreement e heap
  have valid := nestedEntry e k heap (b := b) pick
  have safe : CallSafe a s := by
    intro _
    refine ⟨child,rfl,rfl,rfl,rfl,k.arguments.1,?_,valid⟩
    rw [k.arguments.2.1]
    change reg a.initial .x2 - 32 + 16 = reg a.initial .x2 - 16
    bv_omega
  have own : allocatedBlock child.heap (Quic.HeapFree.Registered.offsetWord (bytes a s) arg) = some b := by
    change allocatedBlock heap (readLE (bytes a s) (reg s .x11).toNat 8) = _
    rw [k.offset]
    exact pick
  obtain ⟨t,run,abi,_,result⟩ := Quic.HeapFree.RISCV64.release_execution valid b own
  have geo : Geometry .linuxRV p := e.geometry
  have step : Quic.HeapFree.RISCV64.Steps p.heapEntry (releaseTrace arg heap b) s t := run.2.1
  rw [argEq,show releaseTrace q heap b = releaseTrace q h b from releaseTrace_view q h agree b] at step
  have ret : t.regs.get? .PC = some (returnPC a.callee) := abi.1
  have fr : ProtectedFrame a.footprint s t := abi.2.2
  have base : arg.state = p.state := k.arguments.1
  have out : bytes a t = Quic.HeapFree.Registered.outputBytes (bytes a s) arg heap := result
  have mem : MemoryFrame p.stateRegion.Contains (bytes a s) (bytes a t) := by
    intro v outside
    rw [out,Quic.HeapFree.Registered.outputBytes,if_neg]
    rw [base]
    exact outside
  have next : Control a t := by
    refine ⟨k.ctl.call.trans fr,?_,k.ctl.memory.trans (mem.weaken (fun _ h => Or.inl h)),
      k.ctl.saved.stateWrite geo mem⟩
    change t.regs.get? .x2 = some (frame p)
    rw [← fr.1 .x2 (by simp [ScratchRegister])]
    exact k.ctl.sp
  obtain ⟨u,back,pc,ctl,same⟩ := repeat_round e next ret
  have trace := steps_append (embed_callee step) back
  let es := releaseTrace q h b
  have split := callee_trace_head q h b
  have away : ∀ ev ∈ es.tail ++ continuedTrace p, ev.pc ≠ p.heapEntry := by
    intro ev mem
    exact (List.mem_append.mp mem).elim (callee_trace_away q h b ev)
      (sites_away geo (es := continuedTrace p) (offsets := [46]) rfl (by decide) ev)
  have checked : Checked (CallSafe a) p.entry p.heapEntry (es ++ continuedTrace p) s u := by
    change Steps p.entry p.heapEntry (es ++ continuedTrace p) s u at trace
    unfold es at trace ⊢
    rw [split] at trace ⊢
    exact Checked.oneCall trace away safe (CallSafe.wrapperPC geo (off := 14) (by decide)
      (by rw [show p.entry = _ from buffer_entry e]; exact pc.pc))
  refine ⟨u,checked,pc,ctl,?_,?_⟩
  · intro i hi
    have word : Quic.HeapFree.Registered.offsetWord (bytes a s) arg = off := k.offset
    change bytes a u (p.state.toNat + i) = _
    rw [same,out,Quic.HeapFree.Registered.outputBytes,word,base]
    have fit : i < arg.extent := hi
    rw [if_pos ⟨Nat.le_add_right _ _, by omega⟩,Nat.add_sub_cancel_left]
    exact viewAfter h agree off i hi
  · intro ev hem
    rcases List.mem_append.mp hem with here|here
    · obtain ⟨member,used,_⟩ := Quic.HeapFree.allocatedBlock_spec pick
      exact liftScope geo (Quic.HeapFree.RISCV64.release_scope (heap := h) (nestedLease e)
        member used ev here)
    · cases List.mem_singleton.mp here
      exact plainEvent geo 46 (by decide)

end Quic.StreamDropRx.RISCV64
