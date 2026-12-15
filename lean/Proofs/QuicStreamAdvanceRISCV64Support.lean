import Proofs.QuicStreamAdvanceRISCV64Nested

noncomputable section
namespace Quic.StreamAdvance.RISCV64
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

structure CallReady (a : Invocation) (s : RAMMachine) (off : Nat) : Prop where
  pc : s.regs.get? .PC = some a.callee.actualEntry
  link : s.regs.get? .x1 = some (returnPC a.callee)
  ctl : Control a s
  arg0 : s.regs.get? .x10 = some (buffers a).state
  arg1 : s.regs.get? .x11 = some (nestedOffset (buffers a))
  payload : readLE (bytes a s) (nestedOffset (buffers a)).toNat 8 = off

variable {off : Nat}

theorem CallReady.arguments (k : CallReady a s off) :
    reg s .x10 = (buffers a).state ∧ reg s .x11 = nestedOffset (buffers a) ∧
    reg s .x2 = frame (buffers a) ∧ reg s .x1 = returnPC a.callee := by
  have sp : s.regs.get? .x2 = some (frame (buffers a)) := k.ctl.sp
  simp [reg,k.arg0,k.arg1,sp,k.link]

theorem CallReady.agreement (e : Loaded l a) (k : CallReady a s off)
    (h : Heap (fun i => bytes a s ((reg s .x10).toNat + i)) a.extent) :
    Quic.HeapFree.RISCV64.buffers a.callee.actualEntry (nestedInvocation a s h) =
      traceBuffers (buffers a) := by
  obtain ⟨x,y,z,w⟩ := k.arguments
  change Quic.HeapFree.Registered.Buffers.mk _ (reg s .x10) (reg s .x11) (reg s .x2) (reg s .x1)
    a.extent = traceBuffers _
  rw [x,y,z,w,(actual_release e).2.2,← buffer_entry e]; rfl

theorem CallReady.offset (k : CallReady a s off) :
    readLE (bytes a s) (reg s .x11).toNat 8 = off := by
  rw [k.arguments.2.1]
  exact k.payload

theorem nestedEntry (e : Loaded l a) (k : CallReady a s off)
    (h : Heap (fun i => bytes a s ((reg s .x10).toNat + i)) a.extent)
    {b : Block} (pick : allocatedBlock h off = some b) :
    LoadedEntry a.callee (nestedInvocation a s h) := by
  let p := buffers a
  let q := Quic.HeapFree.RISCV64.buffers a.callee.actualEntry (nestedInvocation a s h)
  have eq : q = traceBuffers p := k.agreement e h
  have g : Geometry .linuxRV p := e.geometry
  have support (v : Address) (w : Nat) (h : siteWrite q v w) : canWrite p v w := by
    rw [eq] at h
    rcases h with ⟨⟨rfl,align⟩|⟨rfl,align⟩,region⟩
    · exact ⟨Or.inl rfl,align,Or.inl region⟩
    · exact ⟨Or.inr rfl,align,Or.inl region⟩
  have visible (v : Address) (w : Nat) (h : siteRead q v w) : canRead p v w := by
    rw [eq] at h
    rcases h with ⟨width,align,state|arg⟩
    · exact ⟨Or.inr width,align,Or.inl state⟩
    · have fit := (stackFit g (d := 16) (by decide)).1
      exact ⟨Or.inr width,align,Or.inr (Or.inr ⟨Nat.le_trans fit.1 arg.1,Nat.le_trans arg.2 fit.2⟩)⟩
  have code (i : Nat) (hi : i < imageBytes.length) :
      (p.callee .linuxRV).Contains (a.callee.actualEntry + BitVec.ofNat 64 i) :=
    address_inside _ g.heapCodeValid hi
  have sp : s.regs.get? .x2 = some (frame p) := k.ctl.sp
  have f := k.ctl.call
  refine ⟨k.pc,?_,?_,?_,?_,?_,?_,e.codeAligned.2,?_,k.link,?_,
    fun v z w h => e.writeInjective v z w (support v w h),
    fun v w h => e.writeLinear v w (support v w h),
    fun v w h => e.writesApart v w (support v w h),
    fun t ht => e.live t (f.trans ht),fun t ht => e.translation t (f.trans ht),
    fun i hi => e.codeProtected _ (Or.inr (code i hi)),?_,
    fun t ht => e.calleeFetch t (f.trans ht),
    fun t ht v w h => e.loads t (f.trans ht) v w (visible v w h),
    fun t ht v w h => e.stores t (f.trans ht) v w (support v w h)⟩
  · change s.regs.get? .x10 = some q.state
    rw [eq]; exact k.arg0
  · change s.regs.get? .x11 = some q.offset
    rw [eq]; exact k.arg1
  · change s.regs.get? .x2 = some q.stack
    rw [eq]; exact sp
  · change Linked a.callee q (mappedRead a.physical s)
    rw [eq]; exact nestedLink e f
  · change Leases q imageBytes.length 0
    rw [eq]; exact nestedLease e
  · refine Or.inr ⟨b,?_⟩
    change allocatedBlock h (readLE (bytes a s) (reg s .x11).toNat 8) = _
    rw [k.offset]; exact pick
  · change q.stack.toNat % 16 = 0
    rw [eq]
    change (frame p).toNat % 16 = 0
    rw [frameNat g]
    have ha : p.sp.toNat % 16 = 0 := e.stackAligned
    have hn : 48 ≤ p.sp.toNat := g.stackNonWrapping
    omega
  · rw [(actual_release e).2.2]
    exact address_aligned e 130 (by decide)
  · intro i hi
    exact (keptRead e f _ (Or.inr (code i hi))).trans (e.calleeCode i hi)

end Quic.StreamAdvance.RISCV64
