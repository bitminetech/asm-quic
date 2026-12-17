import Proofs.QuicConnFreeX86Link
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

open Quic.HeapAlloc (Heap Block)

open Quic.HeapFree (allocatedBlock)
open Quic.HeapFree.Registered (returnPC Leases Linked)
variable {rx : Site} {off : Nat}

structure Calling (a : Invocation os) (s : Cpu) (rx : Site) (off : Nat) : Prop where
  frame : Framed a s
  offset : readLE (bytes s.mem) (releaseCell (buffers a)).toNat 8 = off
  pc : s.rip = (buffers a).heapEntry
  live : s.ms = none
  arg0 : s.regs.rdi = (buffers a).state
  arg1 : s.regs.rsi = releaseCell (buffers a)
  sp : s.regs.rsp = (heapArgs (buffers a) rx).stack
  link : s.mem.readSize .q s.regs.rsp = (heapArgs (buffers a) rx).continuation
  df : s.flags.df = false

def heapInvocation (a : Invocation os) (s : Cpu) (h : Heap (fun i => bytes s.mem ((s.regs.rdi).toNat + i)) a.extent) :
    Quic.HeapFree.X86_64.Invocation := ⟨s,a.extent,h,a.readable,a.writable,a.executable⟩

theorem Calling.matching (e : Loaded load a) (k : Calling a s rx off)
    (h : Heap (fun i => bytes s.mem ((s.regs.rdi).toNat + i)) a.extent) :
    Quic.HeapFree.X86_64.buffers (a.calls.heap rx).actualEntry (heapInvocation a s h) =
      heapArgs (buffers a) rx := by
  unfold Quic.HeapFree.X86_64.buffers heapInvocation
  dsimp only
  rw [e.link.heap_target rx,k.link,k.sp,k.arg0,k.arg1]
  rfl

theorem nestedEntry (e : Loaded load a) (k : Calling a s rx off)
    (h : Heap (fun i => bytes s.mem ((s.regs.rdi).toNat + i)) a.extent)
    (pick : off = 0 ∨ ∃ b, allocatedBlock h off = some b) :
    Quic.HeapFree.X86_64.LoadedEntry (a.calls.heap rx) (heapInvocation a s h) := by
  let p := buffers a
  let child := heapInvocation a s h
  let q := Quic.HeapFree.X86_64.buffers (a.calls.heap rx).actualEntry child
  have eq : q = heapArgs p rx := k.matching e h
  have g : Geometry os.profile p := e.geometry
  have sz := sizes os p
  have nest := nested g sz (stackMod e) rx
  have linked : Linked (a.calls.heap rx) q (s.mem.read) := by
    rw [eq]
    exact release_linked g e.link e.incoming.1 (congrArg (·.actualEntry) e.caller)
      (wrapper_bytes e k.frame) rx nest (return_address e rx)
  have payload : readLE (bytes s.mem) q.offset.toNat 8 = off := by rw [eq]; exact k.offset
  have entry : (a.calls.heap rx).actualEntry = p.heapEntry := e.link.heap_target rx
  have alignment : (heapArgs p rx).stack.toNat % 16 = 8 := by
    simp [heapArgs, BitVec.toNat_sub]
    have align : p.sp.toNat % 16 = 8 := e.stackAligned
    have bound := g.stackNonWrapping
    rw [sz.stack] at bound
    omega
  have offset : Quic.HeapFree.Registered.validOffset (bytes s.mem) q child.heap :=
    by
      change readLE (bytes s.mem) q.offset.toNat 8 = 0 ∨ ∃ b, allocatedBlock h (readLE (bytes s.mem) q.offset.toNat 8) = some b
      rw [payload]
      exact pick
  have leases : Leases q Quic.HeapFree.X86_64.image.length 8 := by
    rw [eq]
    exact nest.leases g
  refine ⟨k.pc.trans entry.symm,k.live,?_,linked,leases,offset,?_,?_,k.df,
    by change s.regs.rsp.toNat % 16 = 8; rw [k.sp]; exact alignment,?_,?_,?_⟩
  · intro i hi
    rw [entry]
    have small : i < 208 := hi
    exact (k.frame _ (g.text .heap (n := i) (by rw [sz.heap]; exact small))).trans
      (e.calleeImage i hi)
  · intro v hit
    change q.stateRegion.Contains v ∨ q.offsetRegion.Contains v ∨ (Region.mk q.stack 8).Contains v at hit
    rw [eq] at hit
    apply e.readable
    exact hit.elim Or.inl (fun h => .inr (.inr
      (h.elim (submem nest.arg) (submem nest.frame))))
  · intro v hit
    change q.stateRegion.Contains v at hit
    rw [eq] at hit
    exact e.writable v (.inl hit)
  · intro i hi
    rw [entry]
    exact (e.codeExecutable _ (Part.member .heap _ _) _
      (g.site .heap (d := i) (by rw [sz.heap]; exact hi))).1
  · intro i hi
    rw [entry]
    exact (e.codeExecutable _ (Part.member .heap _ _) _
      (g.site .heap (d := i) (by rw [sz.heap]; exact Quic.HeapFree.X86_64.site_bound hi))).2
  · rw [← return_address e rx]
    exact (e.codeExecutable _ (Part.member .wrapper _ _) _ nest.back).2

end Quic.ConnFree.X86_64
