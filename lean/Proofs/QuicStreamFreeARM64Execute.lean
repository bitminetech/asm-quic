import Proofs.QuicStreamFreeARM64Effect
import Proofs.QuicStreamFreeARM64Fetch
import Proofs.QuicStreamFreeARM64Bound
import Proofs.QuicStreamAdvanceARM64Memory
import Proofs.QuicStreamFreeFence

namespace Quic.StreamFree.ARM64

open Arm64
open Quic.Baseline Quic.StreamFree.Registered
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.HeapAlloc (Heap Block)

open Quic.HeapFree (allocatedBlock after)
open Quic.StreamDropRx (viewHeap)
open Quic.HeapFree.Registered (returnPC)
variable {rx : Bool} {off : Nat} {m : Bytes}

structure Parked (a : Invocation os) (s : State) (rx : Bool) (off : Nat) (m : Bytes) : Prop where
  call : Calling a s rx off
  view : View (buffers a) (bytes s.mem) m
  spill : Spill (saveBase (buffers a)) (saved a) (bytes s.mem)
  vector : s.vregs = a.initial.vregs
  thread : s.tpidrEl0 = a.initial.tpidrEl0
  fpsr : s.fpsr = a.initial.fpsr
  reserved : reg s 18 = reg a.initial 18 ∧ s.regs.read 31 = a.initial.regs.read 31
  state : reg s 27 = (buffers a).state
  stream : reg s 20 = ptr (buffers a) a.input.layout.stream
  conn : reg s 21 = ptr (buffers a) a.input.layout.conn

theorem spill_scope (e : Loaded load a) (i : Nat) (hi : i < (saved a).length) :
    inside ((buffers a).stackRead os.profile) (saveBase (buffers a) + BitVec.ofNat 64 (8 * i)) 8 := by
  let p := buffers a
  have sz := sizes os p
  change i < 12 at hi
  have base : saveBase p = p.stackBase os.profile := by
    unfold saveBase frameBase Buffers.stackBase
    rw [sz.stack]
    rfl
  rw [base]
  exact e.geometry.frameRead (by rw [sz.stack,sz.caller]; omega) (by decide)

theorem execute_release (e : Loaded load a) (k : Parked a s rx off m)
    (h : Heap m a.extent) {b : Block} (pick : allocatedBlock h off = some b) :
    ∃ t, Runs a (heapLog (heapArgs (buffers a) rx) off (shape h)) s t ∧
      Control a (after h off) t ∧ t.pc = (heapArgs (buffers a) rx).continuation := by
  let p := buffers a
  let q := heapArgs p rx
  let observed : Bytes := fun i => bytes s.mem ((reg s 0).toNat + i)
  have agree : ∀ i < a.extent, observed i = m i := by
    intro i hi
    unfold observed
    rw [k.call.arg0]
    exact k.view i hi
  let actual := viewHeap h agree
  let child := heapInvocation a s actual
  let edge := a.calls.release rx
  let args := Quic.HeapFree.ARM64.buffers edge.actualEntry child
  have matchArgs : args = q := k.call.matching e actual
  have base : args.state = p.state := congrArg (·.state) matchArgs
  have offset : Quic.HeapFree.Registered.offsetWord (bytes s.mem) args = off := by
    rw [matchArgs]
    exact k.call.offset
  have owned : allocatedBlock actual off = some b := pick
  have selected : allocatedBlock child.heap (Quic.HeapFree.Registered.offsetWord (bytes s.mem) args) =
      some b := by rw [offset]; exact owned
  have valid : Quic.HeapFree.ARM64.LoadedEntry edge child := nestedEntry e k.call actual owned
  have checked : check a .heap s := callee_check (a := a) (rx := rx) valid rfl rfl
  obtain ⟨t,run,ret,sp,live,regs,amb,result⟩ := callee_exec (os := os) valid b selected
  change Quic.HeapFree.ARM64.Steps edge.actualEntry (Quic.HeapFree.ARM64.releaseTrace args actual b) s t at run
  have updated : Updated p (bytes s.mem) (bytes t.mem) (after h off) :=
    heap_updated (q := args) base rfl offset h agree result
  have spill : Spill (saveBase p) (saved a) (bytes t.mem) :=
    k.spill.keep (fun i hi => updated.word e.geometry (spill_scope e i hi))
  have dest : edge.actualEntry = p.heapEntry := e.link.heap rx
  have here : Quic.HeapFree.ARM64.Steps p.heapEntry (Quic.HeapFree.ARM64.releaseTrace q actual b) s t := by
    rw [dest,matchArgs] at run
    exact run
  have path : Runs a (heapLog q off (shape h)) s t := by
    have same := (Quic.StreamDrop.ARM64.releaseTrace_view q h agree b).trans
      (heapLog_eq (p := q) (h := h) pick).symm
    exact Eq.mp (congrArg (fun es => Runs a es s t) same)
      (heap_path e checked (rx := rx) (h := actual) (b := b) here)
  refine ⟨t,path,?_,ret.trans (return_address e rx).symm⟩
  have lease := (nested e.geometry (sizes os p) (stackMod e) rx).leases e.geometry
  have image : Quic.HeapFree.ARM64.HasImage p.heapEntry s.mem := dest ▸ valid.image
  have facts := Quic.HeapFree.allocatedBlock_spec owned
  have scope := Quic.HeapFree.ARM64.release_scope (p := q) (m := observed) (heap := actual)
    lease facts.1 facts.2.1
  have change := Quic.StreamDrop.ARM64.callee_memory (p := q) here image lease scope
  have system := callee_system (p := q) here image lease scope
  have frame : MemoryFrame p.stateRegion.Contains s.mem t.mem :=
    ⟨change.outside,change.perm,change.readable⟩
  exact ⟨k.call.frame.extend (frame.weaken (fun _ h => .inl h)),updated.view,spill,live,
    amb.trans k.vector,(congrArg Prod.fst system).trans k.thread,
    (congrArg Prod.snd system).trans k.fpsr,⟨(regs 18 (by decide)).trans k.reserved.1,
      (regs 31 (by decide)).trans k.reserved.2⟩,
    sp.trans k.call.sp, (regs 27 (by decide)).trans k.state,
    (regs 20 (by decide)).trans k.stream,(regs 21 (by decide)).trans k.conn⟩

end Quic.StreamFree.ARM64
