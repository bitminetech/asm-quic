import Proofs.QuicInitialKeysRISCV64Launch
noncomputable section
namespace Quic.InitialKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InitialKeys.Registered
open Quic.HkdfExtract (atByte within)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


open Quic.ExpandLabel (collect_eq)

theorem Issued.sp (h : Issued p base s t) : stackPointer t = stack s := by
  have sp : t.regs.get? .x2 = some (stack s) := h.held.sp
  simp [stackPointer,sp]

theorem Issued.dstEq (h : Issued p base s t) : Quic.InitialDerive.RISCV64.dst t = dst s := by
  have reg : t.regs.get? .x10 = some (dst s) := h.output
  simp [Quic.InitialDerive.RISCV64.dst,reg]

theorem Issued.cidEq (h : Issued p base s t) : Quic.InitialDerive.RISCV64.cid t = cid s := by
  have reg : t.regs.get? .x11 = some (cid s) := h.source
  simp [Quic.InitialDerive.RISCV64.cid,reg]

theorem Issued.retEq (h : Issued p base s t) : link t = offset base 52 := by
  simp [link,h.ret]

theorem Issued.low (h : Issued p base s t) : Quic.InitialDerive.RISCV64.bottom t = bottom s := by
  unfold Quic.InitialDerive.RISCV64.bottom
  rw [h.sp];unfold stack bottom;bv_omega

theorem Issued.args (h : Issued p base s t) : Quic.InitialDerive.RISCV64.pointers (childPC base) t = pointers base s := by
  unfold Quic.InitialDerive.RISCV64.pointers pointers
  rw [h.dstEq,h.cidEq]

theorem Issued.same (h : Issued p base s t) (e : Entry p base s perm) (a : Address)
    (away : ¬within (bottom s) 2160 a) : (view p t).byteAt a = (view p s).byteAt a :=
  h.held.same a (fun hit => away (narrow e hit))

theorem Issued.length (h : Issued p base s t) (e : Entry p base s perm) : Quic.InitialDerive.RISCV64.count p t = count p s := by
  unfold Quic.InitialDerive.RISCV64.count count
  rw [h.cidEq]
  apply congrArg BitVec.toNat
  apply mapped_agrees
  intro j hj
  exact h.same e _ (e.buffers.cid.away (show j < 32 by omega))

theorem Issued.scope (h : Issued p base s t) (i : Nat) (own : Quic.InitialDerive.RISCV64.writes p t i) :
    writes p s i := by
  rw [Quic.InitialDerive.RISCV64.writes,h.low,h.dstEq] at own
  rcases own with ⟨j,hj,eq⟩ | hit
  · exact .inl ⟨j,by omega,eq⟩
  · exact .inr hit

theorem Issued.entry (h : Issued p base s t) (e : Entry p base s perm) (g : Grants p base s perm)
    (ok : count p s ≤ 20) : Quic.InitialDerive.RISCV64.Entry p (childPC base) t perm ∧ Quic.InitialDerive.RISCV64.Grants p (childPC base) t perm := by
  obtain ⟨b,resources⟩ := g.resources t ⟨h.frame,h.sp,h.dstEq,h.cidEq,h.held.same⟩
  have room := e.lower
  have aligned := e.spAligned
  have sp : (stackPointer t).toNat = (stackPointer s).toNat - 112 := by rw [h.sp,stackNat e]
  refine ⟨⟨h.pc,childAligned e,b.extent,b.before,b.loaded,b.code,h.held.init,
    by rw [h.sp];exact h.held.sp,by rw [h.dstEq];exact h.output,by rw [h.cidEq];exact h.source,
    by omega,by omega,?_,?_,?_,by rw [h.length e];exact ok,
    by rw [h.cidEq];exact e.cidAligned,e.poolAligned,by rw [h.dstEq];exact e.dstAligned,
    fun a v own => e.unique a v (h.scope _ own),b.contiguous,b.controls,b.fetchRAM,b.readProfile,
    b.reads,b.stores,b.shaAlign,b.shaEnd,b.shaLoaded,b.shaSep,b.routines,b.lease,b.stackRead,
    b.stackWrite,b.imageRead,b.textExecute,b.imageReadOnly⟩,resources⟩
  · rw [h.retEq]
    have := e.aligned
    simp [offset,BitVec.toNat_add];omega
  · rw [h.low,h.args]
    exact splitBuffers e.buffers (by decide)
  · refine Eq.trans (collect_eq ?_) e.literal
    intro i hi
    exact h.same e _ (e.buffers.pool.away hi)

#print axioms Issued.entry
end Quic.InitialKeys.RISCV64
