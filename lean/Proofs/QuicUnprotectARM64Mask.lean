import Proofs.QuicUnprotectReturnBytes
import Expected.QuicUnprotectARM64MaskCode
import Proofs.QuicMaskHeaderARM64
import Proofs.QuicUnprotectARM64Window

namespace Quic.Unprotect.ARM64
open Quic.HkdfExtract (atByte within plus Stack Delta inside)
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}


open Crypto.Baseline (BorrowScope)
variable {scope : BorrowScope}


open Quic.InstallKeys.ARM64 (wordRead)

open Quic.CrxTouches.Registered (read64)
open Quic.MaskHeader.ARM64 (fixedTrace)

theorem maskImage (g : MaskCode base s) {m : Memory}
    (frame : ∀ p, free s p → m.cells p = s.mem.cells p) :
    Quic.MaskHeader.ARM64.HasImage (maskPC base) m := by
  intro i
  have fit : i.val < 17 := i.isLt
  obtain ⟨al,exec,read⟩ := g.image i
  have same (j : Nat) (hj : j < 4) :
      m.cells (offset (maskPC base) (4*i.val) + BitVec.ofNat 64 j) =
      s.mem.cells (offset (maskPC base) (4*i.val) + BitVec.ofNat 64 j) := by
    rw [show offset (maskPC base) (4*i.val) + BitVec.ofNat 64 j = offset (maskPC base) (4*i.val+j) from plus _ _ _]
    have ok := g.clear (4*i.val+j) (by omega)
    exact frame _ ok
  refine ⟨al,?_,(read32_agrees _ _ _ same).trans read⟩
  unfold Memory.canExec at *
  change m.allPerm (fun x => x.x) (offset (maskPC base) (4*i.val)) 4 = true
  rw [allPerm_agrees s.mem m _ _ _ same]
  exact exec

theorem bindMask (e : Entry os base s) (g : MaskCode base s) (h : Filling base s t 272 4) :
    Quic.MaskHeader.ARM64.Entry (maskPC base) (op68 t) := by
  have pc : t.pc = base+272 := h.rip
  have a : Quic.MaskHeader.ARM64.ptr (op68 t) 0 = (pointers s).hp.sample := h.dst
  have b : Quic.MaskHeader.ARM64.ptr (op68 t) 1 = (pointers s).count := h.count
  have c : Quic.MaskHeader.ARM64.ptr (op68 t) 2 = (pointers s).hp.mask := h.mask
  have cb := e.buffers.child (Nat.le_refl _)
  refine ⟨maskImage g (fun _ f => h.stable.clearRead e f),?_,h.live,?_,?_,g.bound,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change t.pc+(-1120) = _
    rw [pc,BitVec.add_assoc,maskPC,BitVec.sub_eq_add_neg];rfl
  · change (t.pc+4).toNat % 4 = 0
    rw [pc,BitVec.add_assoc]
    exact (e.code ⟨69,by cases os <;> decide⟩).1
  · change t.sp.toNat % 16 = 0
    rw [h.sp,stackNat e];have := e.room;have := spMod e;omega
  · rw [a];exact ⟨cb.sampleAligned,e.buffers.headBound⟩
  · rw [b];exact ⟨e.buffers.countAligned,e.buffers.count.bound⟩
  · rw [c];exact ⟨cb.maskAligned,e.buffers.maskBound⟩
  · rw [a]
    intro i j hi hj eq
    apply (g.clear i hi).2
    rw [show offset (maskPC base) i = atByte (pointers s).hp.sample j from eq]
    exact .inr (inside e.buffers.scratch.bound (by omega))
  · intro r ne
    have cases : r = 1 ∨ r = 2 := by omega
    rcases cases with rfl|rfl
    · change Quic.MaskHeader.ARM64.separate (Quic.MaskHeader.ARM64.ptr (op68 t) 1) 8 _ _
      rw [a,b];exact fun _ _ hi hj => e.buffers.countSep hi hj
    · change Quic.MaskHeader.ARM64.separate (Quic.MaskHeader.ARM64.ptr (op68 t) 2) 8 _ _
      rw [a,c];exact fun _ _ hi hj => e.buffers.maskSep hi hj
  · rw [a];exact h.stable.keep.readable _ _ (e.workRead 3368 8 (by decide))
  · rw [b]
    apply h.stable.keep.readable
    change s.mem.canRead (atByte (atByte (reg s 4) 3368) 8) 8 = true
    rw [plus];exact e.workRead _ _ (by decide)
  · rw [c];exact h.stable.keep.readable _ _ (e.workRead 3384 8 (by decide))
  · rw [a];change t.mem.canWrite _ 8 = true
    rw [Quic.MessageHash.ARM64.writable h.stable.keep];exact e.workWrite 3368 8 (by decide)
  · change Quic.MaskHeader.ValidWidth (t.mem.read64 (reg t 1))
    rw [h.count,wordRead,h.data.width];exact (width_ok _ _).1

end Quic.Unprotect.ARM64
