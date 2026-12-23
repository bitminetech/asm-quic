import Proofs.QuicUnprotectRISCV64Launch

noncomputable section
namespace Quic.Unprotect.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.Unprotect.Registered
open Quic.HkdfExtract (atByte within Stack Delta inside plus)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}





theorem Ready.stackEq (h : Ready p base s t) : stackPointer t = stack s := by
  have r : t.regs.get? .x2 = some (stack s) := h.held.sp
  simp [stackPointer,r]

theorem Ready.args (h : Ready p base s t) :
    Quic.HpCore.RISCV64.key t = (pointers s).hp.key ∧
    Quic.HpCore.RISCV64.sample t = (pointers s).hp.sample ∧
    Quic.HpCore.RISCV64.mask t = (pointers s).hp.mask := by
  have x : t.regs.get? .x10 = some (pointers s).hp.key := h.key
  have y : t.regs.get? .x11 = some (pointers s).hp.sample := h.sample
  have z : t.regs.get? .x12 = some (pointers s).hp.mask := h.mask
  simp [Quic.HpCore.RISCV64.key,Quic.HpCore.RISCV64.sample,Quic.HpCore.RISCV64.mask,x,y,z]

theorem Ready.pointersEq (h : Ready p base s t) :
    Quic.HpCore.RISCV64.pointers t = (pointers s).hp := by
  rw [Quic.HpCore.RISCV64.pointers,h.args.1,h.args.2.1,h.args.2.2]

theorem Ready.low (h : Ready p base s t) : Quic.HpCore.RISCV64.bottom t = bottom s := by
  rw [Quic.HpCore.RISCV64.bottom,h.stackEq]
  unfold stack bottom
  bv_omega

theorem Ready.widen (h : Ready p base s t) (hit : Quic.HpCore.RISCV64.writes p t i) :
    writes p s i := by
  rw [Quic.HpCore.RISCV64.writes,h.low,h.args.2.2] at hit
  rcases hit with ⟨j,hj,eq⟩|⟨j,hj,eq⟩
  · exact .inl ⟨j,by omega,eq⟩
  · refine .inr (.inr ⟨16+j,by omega,?_⟩)
    change (p.physical (atByte (work s+3368) (16+j))).toNat = i
    rw [←plus]
    have shift : atByte (work s+3368) 16 = (pointers s).hp.mask := by
      unfold atByte;rw [BitVec.add_assoc];rfl
    rw [shift];exact eq

theorem Ready.linkEq (h : Ready p base s t) : link t = offset base 170 := by simp [link,h.ra]

theorem Ready.bind (h : Ready p base s t) (e : Entry p base s perm) (g : Grants p base s perm) :
    Quic.HpCore.RISCV64.Entry p (childPC base) t perm ∧
      Quic.HpCore.RISCV64.Grants p (childPC base) t perm := by
  obtain ⟨r,child⟩ := g.resources t ⟨h.frame,h.stackEq,h.pointersEq⟩
  have lo := e.lower
  have align := e.aligned
  refine ⟨⟨h.pc,?_,r.extent,r.loaded,r.code,h.held.init,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    r.contiguous,r.controls,r.fetchRAM,r.readProfile,r.reads,r.stores⟩,child⟩
  · simp [childPC,BitVec.toNat_sub];omega
  · rw [h.stackEq];exact h.held.sp
  · rw [h.args.1];exact h.key
  · rw [h.args.2.1];exact h.sample
  · rw [h.args.2.2];exact h.mask
  · rw [h.stackEq];exact (floor e).aligned
  · rw [h.stackEq,stackNat e];omega
  · rw [h.linkEq];simp [offset,BitVec.toNat_add];omega
  · rw [h.low,h.pointersEq];exact e.buffers.child (by decide)
  · exact fun a b hit => e.unique a b (h.widen hit)

end Quic.Unprotect.RISCV64
