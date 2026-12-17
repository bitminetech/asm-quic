import Proofs.QuicStreamFreeRISCV64Link
import Expected.QuicStreamFreeRISCV64
import Proofs.QuicHeapFreeRISCV64
import Proofs.RISCV64Resident
import Proofs.QuicStreamFreeRISCV64Fetch

noncomputable section
namespace Quic.StreamFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFree.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.HeapFree.RISCV64 (siteRead siteWrite imageBytes)

open Quic.HeapFree (allocatedBlock)
open Quic.HeapFree.Registered (returnPC Leases Linked)
variable {rx : Bool} {off : Nat}

structure Calling (a : Invocation) (s : RAMMachine) (rx : Bool) (off : Nat) : Prop where
  frame : Framed a s
  offset : readLE (bytes a s) (releaseCell (buffers a)).toNat 8 = off
  pc : s.regs.get? .PC = some (buffers a).heapEntry
  arg0 : s.regs.get? .x10 = some (buffers a).state
  arg1 : s.regs.get? .x11 = some (releaseCell (buffers a))
  sp : s.regs.get? .x2 = some (heapArgs (buffers a) rx).stack
  link : s.regs.get? .x1 = some (heapArgs (buffers a) rx).continuation

def heapInvocation (a : Invocation) (s : RAMMachine) (h : Heap (fun i => bytes a s ((reg s .x10).toNat + i)) a.extent) :
    Quic.HeapFree.RISCV64.Invocation := ⟨s,a.extent,a.physical,a.footprint,h⟩

theorem Calling.matching (e : Loaded load a) (k : Calling a s rx off)
    (h : Heap (fun i => bytes a s ((reg s .x10).toNat + i)) a.extent) :
    Quic.HeapFree.RISCV64.buffers (a.calls.release rx).actualEntry (heapInvocation a s h) =
      heapArgs (buffers a) rx := by
  unfold Quic.HeapFree.RISCV64.buffers heapInvocation
  dsimp only
  rw [e.link.heap rx,show reg s .x10 = (buffers a).state by simp [reg,k.arg0],
    show reg s .x11 = releaseCell (buffers a) by simp [reg,k.arg1],
    show reg s .x2 = (heapArgs (buffers a) rx).stack by simp [reg,k.sp],
    show reg s .x1 = (heapArgs (buffers a) rx).continuation by simp [reg,k.link]]
  rfl

theorem nestedEntry (e : Loaded load a) (k : Calling a s rx off)
    (h : Heap (fun i => bytes a s ((reg s .x10).toNat + i)) a.extent)
    {b : Block} (pick : allocatedBlock h off = some b) :
    Quic.HeapFree.RISCV64.LoadedEntry (a.calls.release rx) (heapInvocation a s h) := by
  let p := buffers a
  let child := heapInvocation a s h
  let q := Quic.HeapFree.RISCV64.buffers (a.calls.release rx).actualEntry child
  have eq : q = heapArgs p rx := k.matching e h
  have g : Geometry .linuxRV p := e.geometry
  have sz := sizes p
  have nest := nested g sz (stackMod e) rx
  have linked : Linked (a.calls.release rx) q (mappedRead a.physical s) := by
    rw [eq]
    exact release_linked g e.link e.incoming.1 (congrArg (·.actualEntry) e.caller)
      (wrapper_bytes e k.frame.1) rx nest (return_address e rx)
  have payload : readLE (bytes a s) q.offset.toNat 8 = off := by rw [eq]; exact k.offset
  have entry : (a.calls.release rx).actualEntry = p.heapEntry := e.link.heap rx
  have alignment : (heapArgs p rx).stack.toNat % 16 = 0 := by
    have base : (heapArgs p rx).stack = p.stackBase .linuxRV := by
      unfold Buffers.stackBase
      rw [sz.stack]
      rfl
    rw [base,g.baseNat,sz.stack]
    have align : p.sp.toNat % 16 = 0 := e.stackAligned
    have bound := g.stackNonWrapping
    rw [sz.stack] at bound
    omega
  have offset : Quic.HeapFree.Registered.validOffset (bytes a s) q child.heap :=
    Or.inr ⟨b,by
      change allocatedBlock h (readLE (bytes a s) q.offset.toNat 8) = _
      rw [payload]
      exact pick⟩
  have leases : Leases q Quic.HeapFree.RISCV64.imageBytes.length 0 := by
    rw [eq]
    exact nest.leases g
  have support (v : Address) (w : Nat) (h : siteWrite q v w) : canWrite p v w := by
    rw [eq] at h
    rcases h with ⟨⟨rfl,align⟩|⟨rfl,align⟩,region⟩
    · exact ⟨Or.inl rfl,align,Or.inl region⟩
    · exact ⟨Or.inr rfl,align,Or.inl region⟩
  have visible (v : Address) (w : Nat) (h : siteRead q v w) : canRead p v w := by
    rw [eq] at h
    rcases h with ⟨width,align,state|arg⟩
    · exact ⟨width,align,Or.inl state⟩
    · have fit := nest.arg
      exact ⟨width,align,Or.inr (Or.inr ⟨Nat.le_trans fit.1 arg.1,Nat.le_trans arg.2 fit.2⟩)⟩
  have code (i : Nat) (hi : i < imageBytes.length) :
      (p.callee .linuxRV).Contains (p.heapEntry + BitVec.ofNat 64 i) :=
    g.site .heap (d := i) hi
  have f := k.frame.1
  have lr := return_address e rx
  refine ⟨k.pc.trans (congrArg some entry.symm),?_,?_,?_,linked,leases,offset,
    by rw [entry]; exact e.codeAligned.2,?_,k.link.trans (congrArg some lr),?_,
    fun v z w h => e.writeInjective v z w (support v w h),
    fun v w h => e.writeLinear v w (support v w h),
    fun v w h => e.writesApart v w (support v w h),
    fun t ht => e.live t (f.trans ht),fun t ht => e.translation t (f.trans ht),
    ?_,?_,?_,
    fun t ht v w h => e.loads t (f.trans ht) v w (visible v w h),
    fun t ht v w h => e.stores t (f.trans ht) v w (support v w h)⟩
  · change s.regs.get? .x10 = some q.state
    rw [eq]; exact k.arg0
  · change s.regs.get? .x11 = some q.offset
    rw [eq]; exact k.arg1
  · change s.regs.get? .x2 = some q.stack
    rw [eq]; exact k.sp
  · change q.stack.toNat % 16 = 0
    rw [eq]; exact alignment
  · rw [← lr]
    change Sail.BitVec.access ((buffers a).entry + _) 0 = _
    rw [e.entry]
    cases rx
    · exact address_aligned e 82 (by decide)
    · exact address_aligned e 112 (by decide)
  · intro i hi
    rw [entry]
    exact e.codeProtected _ (Part.member .heap _ _) _ (code i hi)
  · intro i hi
    rw [entry]
    have safe := e.codeProtected _ (Part.member .heap _ _) _ (code i hi)
    have same := f.ram _ safe
    change a.initial.mem[(a.physical (p.heapEntry + BitVec.ofNat 64 i)).toNat]? =
      s.mem[(a.physical (p.heapEntry + BitVec.ofNat 64 i)).toNat]? at same
    change mappedRead a.physical s (p.heapEntry + BitVec.ofNat 64 i) = _
    unfold mappedRead
    rw [← same]
    exact e.calleeCode i hi
  · intro t ht i hi
    rw [entry]
    exact e.calleeFetch t (f.trans ht) i hi

end Quic.StreamFree.RISCV64
