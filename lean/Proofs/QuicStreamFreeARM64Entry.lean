import Proofs.QuicStreamFreeARM64Link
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

open Quic.HeapFree (allocatedBlock)
open Quic.HeapFree.Registered (returnPC Leases Linked)
variable {rx : Bool} {off : Nat}

structure Calling (a : Invocation os) (s : State) (rx : Bool) (off : Nat) : Prop where
  frame : Framed a s
  offset : readLE (bytes s.mem) (releaseCell (buffers a)).toNat 8 = off
  pc : s.pc = (buffers a).heapEntry
  live : s.status = .Running
  arg0 : reg s 0 = (buffers a).state
  arg1 : reg s 1 = releaseCell (buffers a)
  sp : s.sp = (heapArgs (buffers a) rx).stack
  link : reg s 30 = (heapArgs (buffers a) rx).continuation

def heapInvocation (a : Invocation os) (s : State) (h : Heap (fun i => bytes s.mem ((reg s 0).toNat + i)) a.extent) :
    Quic.HeapFree.ARM64.Invocation := ⟨s,a.extent,h⟩

theorem Calling.matching (e : Loaded load a) (k : Calling a s rx off)
    (h : Heap (fun i => bytes s.mem ((reg s 0).toNat + i)) a.extent) :
    Quic.HeapFree.ARM64.buffers (a.calls.release rx).actualEntry (heapInvocation a s h) =
      heapArgs (buffers a) rx := by
  unfold Quic.HeapFree.ARM64.buffers heapInvocation
  dsimp only
  change Quic.HeapFree.Registered.Buffers.mk _ (reg s 0) (reg s 1) s.sp (reg s 30) a.extent = _
  rw [e.link.heap rx,k.link,k.sp,k.arg0,k.arg1]
  rfl

theorem nestedEntry (e : Loaded load a) (k : Calling a s rx off)
    (h : Heap (fun i => bytes s.mem ((reg s 0).toNat + i)) a.extent)
    {b : Block} (pick : allocatedBlock h off = some b) :
    Quic.HeapFree.ARM64.LoadedEntry (a.calls.release rx) (heapInvocation a s h) := by
  let p := buffers a
  let child := heapInvocation a s h
  let q := Quic.HeapFree.ARM64.buffers (a.calls.release rx).actualEntry child
  have eq : q = heapArgs p rx := k.matching e h
  have g : Geometry os.profile p := e.geometry
  have sz := sizes os p
  have nest := nested g sz (stackMod e) rx
  have linked : Linked (a.calls.release rx) q (s.mem.read8) := by
    rw [eq]
    exact release_linked g e.link e.incoming.1 (congrArg (·.actualEntry) e.caller)
      (wrapper_bytes e k.frame) rx nest (return_address e rx)
  have payload : readLE (bytes s.mem) q.offset.toNat 8 = off := by rw [eq]; exact k.offset
  have entry : (a.calls.release rx).actualEntry = p.heapEntry := e.link.heap rx
  have alignment : (heapArgs p rx).stack.toNat % 16 = 0 := by
    have base : (heapArgs p rx).stack = p.stackBase os.profile := by
      unfold Buffers.stackBase
      rw [sz.stack]
      rfl
    rw [base,g.baseNat,sz.stack]
    have align : p.sp.toNat % 16 = 0 := e.stackAligned
    have bound := g.stackNonWrapping
    rw [sz.stack] at bound
    omega
  have offset : Quic.HeapFree.Registered.validOffset (bytes s.mem) q child.heap :=
    Or.inr ⟨b,by
      change allocatedBlock h (readLE (bytes s.mem) q.offset.toNat 8) = _
      rw [payload]
      exact pick⟩
  have leases : Leases q Quic.HeapFree.ARM64.image.length 0 := by
    rw [eq]
    exact nest.leases g
  refine ⟨k.pc.trans entry.symm, k.live, ?_, linked, leases, offset,
    by change s.sp.toNat % 16 = 0; rw [k.sp]; exact alignment, ?_, ?_⟩
  · rw [entry]
    apply MemoryFrame.callee k.frame e.calleeImage
    intro i hi
    exact g.text .heap (n := i) (by rw [sz.heap]; exact hi)
  · intro v w hit
    change inside q.stateRegion v w ∨ inside q.offsetRegion v w at hit
    rw [eq] at hit
    apply Framed.read e k.frame
    exact hit.elim Or.inl (fun arg => .inr (.inr (subinside nest.arg arg)))
  · intro v w hit
    change inside q.stateRegion v w at hit
    rw [eq] at hit
    exact Framed.write e k.frame _ _ (.inl hit)

end Quic.StreamFree.ARM64
