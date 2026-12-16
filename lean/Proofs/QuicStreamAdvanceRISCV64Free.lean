import Proofs.QuicStreamAdvanceRISCV64Loan
import Proofs.QuicStreamDropView

noncomputable section
namespace Quic.StreamAdvance.RISCV64
open Quic.StreamDrop (viewHeap viewAfter viewCoalesce)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamAdvance.Registered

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

theorem liftScope (geo : Geometry .linuxRV p)
    {e : Event} (safe : Quic.HeapFree.Registered.permitted (traceBuffers p) imageBytes.length 0 e) :
    eventAllowed .linuxRV p e := by
  refine ⟨Or.inr (Or.inl safe.1), ?_⟩
  intro op member
  obtain ⟨kind, addr, n⟩ := op
  have fit := safe.2 _ member
  cases kind with
  | write => exact Or.inl fit
  | read =>
    rcases fit with state | offset | stack
    · exact Or.inl state
    · have off := (stackFit geo (d := 16) (by decide)).1
      exact Or.inr (Or.inr ⟨Nat.le_trans off.1 offset.1, Nat.le_trans offset.2 off.2⟩)
    · have atFrame := (stackFit geo (d := 0) (by decide)).1
      rw [slot,show frame p + BitVec.ofNat 64 0 = frame p from BitVec.add_zero _] at atFrame
      exact Or.inr (Or.inr ⟨Nat.le_trans atFrame.1 stack.1,
        Nat.le_trans stack.2 (Nat.le_trans (Nat.le_add_right _ 8) atFrame.2)⟩)

variable {d : Load .linuxRV}

theorem releaseChunk (e : Loaded l a) {off : Nat} (k : CallReady a s off)
    (h : Heap m a.extent) (view : View (buffers a) (arena a s) m)
    {b : Block} (pick : allocatedBlock h off = some b) :
    ∃ t, Segment a d (releaseTrace (traceBuffers (buffers a)) h b) s t ∧
      Located a t 130 ∧ Control a t ∧ View (buffers a) (arena a t) (after h off) := by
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
  have own : allocatedBlock child.heap (Quic.HeapFree.Registered.offsetWord (bytes a s) arg) = some b := by
    change allocatedBlock heap (readLE (bytes a s) (reg s .x11).toNat 8) = _
    rw [k.offset]
    exact pick
  obtain ⟨t,presence,run,abi,_,result⟩ := Quic.HeapFree.RISCV64.release_tracked valid b own
  have geo : Geometry .linuxRV p := e.geometry
  have step : Quic.HeapFree.RISCV64.Steps p.heapEntry (releaseTrace arg heap b) s t := run.2.1
  rw [argEq,show releaseTrace q heap b = releaseTrace q h b from releaseTrace_view q h agree b] at step
  have ret : t.regs.get? .PC = some (returnPC a.callee) := abi.1
  have fr : ResidentFrame a.footprint s t := abi.2.2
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
  have req : reg s .x11 = p.sp - 32 := by
    rw [k.arguments.2.1]
    exact (request_addr p).symm
  refine ⟨t,⟨fun avail r hr => presence r (avail r hr),
    .release child rfl rfl rfl k.arguments.1 req valid step ret,?_⟩,?_,next,?_⟩
  · intro ev here
    obtain ⟨member,used,_⟩ := Quic.HeapFree.allocatedBlock_spec pick
    exact liftScope geo (Quic.HeapFree.RISCV64.release_scope (heap := h) (nestedLease e)
      member used ev here)
  · unfold Located
    rw [buffer_entry e,ret,(actual_release e).2.2];rfl
  · intro i hi
    have word : Quic.HeapFree.Registered.offsetWord (bytes a s) arg = off := k.offset
    change bytes a t (p.state.toNat + i) = _
    rw [out,Quic.HeapFree.Registered.outputBytes,word,base]
    have fit : i < arg.extent := hi
    rw [if_pos ⟨Nat.le_add_right _ _, by omega⟩,Nat.add_sub_cancel_left]
    exact viewAfter h agree off i hi

end Quic.StreamAdvance.RISCV64
