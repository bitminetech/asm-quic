import Proofs.QuicUnprotectReturnBytes
import Expected.QuicUnprotectRISCV64MaskCode
import Proofs.QuicMaskHeaderRISCV64Execution
import Proofs.QuicUnprotectRISCV64Window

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





open Quic.InstallKeys.RISCV64 (wordRead)

open Quic.CrxTouches.Registered (read64)
open Quic.MaskHeader.RISCV64 (fixedTrace)

open Quic.MaskHeader.RISCV64 (Context input)


structure Calling (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  pc : t.regs.get? .PC = some (maskPC base)
  ra : t.regs.get? .x1 = some (offset base 276)
  dst : HasWord t 10 (pointers s).hp.sample
  count : HasWord t 11 (pointers s).count
  mask : HasWord t 12 (pointers s).hp.mask
  frame : Frame s t (writes p s)
  sp : HasWord t 2 (stack s)
  packet : HasWord t 18 (buf s)
  off : HasWord t 19 (pn s)
  scratch : HasWord t 22 (work s)
  slots : Slots p s t
  data : Gathering (bottom s) 1824 (pointers s) (view p s).byteAt (view p t).byteAt 4

theorem maskAligned (e : Entry p base s perm) : (maskPC base).toNat%2 = 0 := by
  have := e.aligned
  simp [maskPC,BitVec.toNat_sub];omega

theorem maskCall (e : Entry p base s perm) (h : Filling p base s t 272 4) :
    ∃ u, Path base t [quiet base 272] u ∧ Calling p base s u := by
  have eq : offset base 272 + ((-1040 : BitVec 21).signExtend 64) = maskPC base := by
    unfold offset maskPC
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  obtain ⟨path,pc,ra,fr⟩ := h.pos.call e (-1040) site272 eq (maskAligned e)
  exact ⟨_,path,pc,ra,h.dst.call (by decide),h.count.call (by decide),h.mask.call (by decide),fr,
    h.sp.call (by decide),h.packet.call (by decide),h.off.call (by decide),h.scratch.call (by decide),
    h.slots,h.data⟩

theorem maskReadGrant (e : Entry p base s perm) :
    readAt p s (pointers s).hp.mask 8 :=
  .inr (.inr ⟨.inr rfl,16,by decide,by
    change work s+3384 = (work s+3368)+16
    rw [BitVec.add_assoc];rfl,(e.buffers.child (Nat.le_refl _)).maskAligned⟩)

theorem bindMask (e : Entry p base s perm) (g : MaskCode p base s) (h : Calling p base s t) :
    ∃ upper status mode, Quic.MaskHeader.RISCV64.Entry (maskContext p base s t upper status mode) := by
  obtain ⟨status,mode,regStatus,mprv,user,modeOk⟩ := e.readProfile t h.frame
  obtain ⟨upper,res⟩ := g.access t h.frame status mode regStatus modeOk
  let c := maskContext p base s t upper status mode
  have cases (r : Fin 3) : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  have permit (r : Fin 3) : readAt p s (input c r) 8 := by
    rcases cases r with rfl|rfl|rfl
    · exact headGrant e
    · exact countGrant e
    · exact maskReadGrant e
  have cb := e.buffers.child (Nat.le_refl _)
  refine ⟨upper,status,mode,res.platform,h.pc,h.dst,h.count,h.mask,h.ra,h.sp,maskAligned e,
    aligned e (off:=276) (by decide),(floor e).aligned,?_,?_,g.bound,g.physical,?_,g.clear,?_,
    res.misa,res.supervisor,res.machine,user,regStatus,mprv,modeOk,
    fun r => (e.reads _ h.frame _ _ (permit r)).2,
    fun r => (e.reads _ h.frame _ _ (permit r)).1,res.write,res.fetchAt,?_⟩
  · intro r;rcases cases r with rfl|rfl|rfl
    · exact cb.sampleAligned
    · exact e.buffers.countAligned
    · exact cb.maskAligned
  · intro r;rcases cases r with rfl|rfl|rfl
    · exact e.buffers.headBound
    · exact e.buffers.count.bound
    · exact e.buffers.maskBound
  · intro r ne a hit
    rcases cases r with rfl|rfl|rfl
    · contradiction
    · exact e.buffers.countFree hit
    · intro out
      change within (pointers s).hp.mask 8 a at hit
      change within (pointers s).hp.sample 8 a at out
      exact e.buffers.maskFree (a:=a) (by unfold within at *;omega) (by unfold within at *;omega)
  · exact fun i hi f => f i hi rfl
  · change Quic.MaskHeader.ValidWidth (mappedBytes (view p t) (pointers s).count 8)
    rw [wordRead,h.data.width];exact (width_ok _ _).1

end Quic.Unprotect.RISCV64
