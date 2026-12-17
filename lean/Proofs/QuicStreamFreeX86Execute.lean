import Proofs.QuicStreamFreeX86Effect
import Proofs.QuicStreamFreeX86Fetch
import Proofs.QuicStreamFreeX86Bound
import Proofs.QuicStreamAdvanceX86Memory
import Proofs.QuicStreamFreeFence

namespace Quic.StreamFree.X86_64

open X86
open Quic.Baseline Quic.StreamFree.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.HeapAlloc (Heap Block)

open Quic.HeapFree (allocatedBlock after)
open Quic.StreamDropRx (viewHeap)
open Quic.HeapFree.Registered (returnPC)
variable {rx : Bool} {off : Nat} {m : Bytes}

structure Parked (a : Invocation os) (s : Cpu) (rx : Bool) (off : Nat) (m : Bytes) : Prop where
  call : Calling a s rx off
  view : View (buffers a) (bytes s.mem) m
  spill : Spill (saveBase (buffers a)) (saved a) (bytes s.mem)
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial
  state : s.regs.r15 = (buffers a).state
  stream : s.regs.rbp = ptr (buffers a) a.input.layout.stream
  conn : s.regs.r12 = ptr (buffers a) a.input.layout.conn

theorem spill_scope (e : Loaded load a) (i : Nat) (hi : i < (saved a).length) :
    inside ((buffers a).stackRead os.profile) (saveBase (buffers a) + BitVec.ofNat 64 (8 * i)) 8 := by
  let p := buffers a
  have sz := sizes os p
  change i < 6 at hi
  have base : saveBase p = p.stackBase os.profile + BitVec.ofNat 64 80 := by
    unfold saveBase frameBase Buffers.stackBase
    rw [sz.stack]
    bv_omega
  rw [base,BitVec.add_assoc,← BitVec.ofNat_add]
  exact e.geometry.frameRead (by rw [sz.stack,sz.caller]; omega) (by decide)

theorem execute_release (e : Loaded load a) (k : Parked a s rx off m)
    (h : Heap m a.extent) {b : Block} (pick : allocatedBlock h off = some b) :
    ∃ t, Runs a (heapLog (heapArgs (buffers a) rx) off (shape h)) s t ∧
      Control a (after h off) t ∧ t.rip = (heapArgs (buffers a) rx).continuation := by
  let p := buffers a
  let q := heapArgs p rx
  let observed : Bytes := fun i => bytes s.mem ((s.regs.rdi).toNat + i)
  have agree : ∀ i < a.extent, observed i = m i := by
    intro i hi
    unfold observed
    rw [k.call.arg0]
    exact k.view i hi
  let actual := viewHeap h agree
  let child := heapInvocation a s actual
  let edge := a.calls.release rx
  let args := Quic.HeapFree.X86_64.buffers edge.actualEntry child
  have matchArgs : args = q := k.call.matching e actual
  have base : args.state = p.state := congrArg (·.state) matchArgs
  have offset : Quic.HeapFree.Registered.offsetWord (bytes s.mem) args = off := by
    rw [matchArgs]
    exact k.call.offset
  have owned : allocatedBlock actual off = some b := pick
  have selected : allocatedBlock child.heap (Quic.HeapFree.Registered.offsetWord (bytes s.mem) args) =
      some b := by rw [offset]; exact owned
  have valid : Quic.HeapFree.X86_64.LoadedEntry edge child := nestedEntry e k.call actual owned
  have checked : check a .heap s := callee_check (a := a) (rx := rx) valid rfl rfl rfl rfl rfl
  obtain ⟨t,run,ret,sp,live,regs,amb,result⟩ := callee_exec (os := os) valid b selected
  change Quic.HeapFree.X86_64.Steps edge.actualEntry (Quic.HeapFree.X86_64.releaseTrace args actual b) s t at run
  have updated : Updated p (bytes s.mem) (bytes t.mem) (after h off) :=
    heap_updated (q := args) base rfl offset h agree result
  have spill : Spill (saveBase p) (saved a) (bytes t.mem) :=
    k.spill.keep (fun i hi => updated.word e.geometry (spill_scope e i hi))
  have dest : edge.actualEntry = p.heapEntry := e.link.heap rx
  have here : Quic.HeapFree.X86_64.Steps p.heapEntry (Quic.HeapFree.X86_64.releaseTrace q actual b) s t := by
    rw [dest,matchArgs] at run
    exact run
  have path : Runs a (heapLog q off (shape h)) s t := by
    have same := (Quic.StreamDrop.X86_64.releaseTrace_view q h agree b).trans
      (heapLog_eq (p := q) (h := h) pick).symm
    exact Eq.mp (congrArg (fun es => Runs a es s t) same)
      (heap_path e checked (rx := rx) (h := actual) (b := b) here)
  refine ⟨t,path,?_,ret.trans (return_address e rx).symm⟩
  have stack : t.regs.rsp = frameBase p := by
    change t.regs.rsp = s.regs.rsp + 8 at sp
    rw [sp,k.call.sp]
    change p.sp - 128 + 8 = p.sp - 120
    bv_omega
  exact ⟨k.call.frame.after_heap updated,updated.view,spill,live,amb.trans k.ambient,stack,
    (regs .r15 (by simp [Quic.HeapFree.X86_64.preserved])).trans k.state,
    (regs .rbp (by simp [Quic.HeapFree.X86_64.preserved])).trans k.stream,
    (regs .r12 (by simp [Quic.HeapFree.X86_64.preserved])).trans k.conn⟩

end Quic.StreamFree.X86_64
