import Proofs.QuicUnprotectPreserve
import Proofs.QuicUnprotectARM64Launch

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

theorem hpImage (g : Grants os base s scope) {m : Memory}
    (frame : ∀ p, free s p → m.cells p = s.mem.cells p) :
    Quic.HpCore.ARM64.HasImage (win os) (childPC base) m := by
  intro i
  have fit : i.val < 39 := by simpa only [Quic.HpCore.ARM64.length] using i.isLt
  obtain ⟨al,exec,read⟩ := g.childCode i
  have same (j : Nat) (hj : j < 4) :
      m.cells (offset (childPC base) (4*i.val) + BitVec.ofNat 64 j) =
      s.mem.cells (offset (childPC base) (4*i.val) + BitVec.ofNat 64 j) := by
    rw [show offset (childPC base) (4*i.val) + BitVec.ofNat 64 j = offset (childPC base) (4*i.val+j) from plus _ _ _]
    have ok := g.childFree (4*i.val+j) (by omega)
    exact frame _ ok
  refine ⟨al,?_,(read32_agrees _ _ _ same).trans read⟩
  unfold Memory.canExec at *
  rw [allPerm_agrees s.mem m _ _ _ same]
  exact exec


theorem regEq (t : State) (r : BitVec 5) : Quic.HpCore.ARM64.reg t r = reg t r := rfl

theorem Ready.args (h : Ready base s t) : Quic.HpCore.ARM64.pointers t = (pointers s).hp := by
  simp only [Quic.HpCore.ARM64.pointers,regEq,h.key,h.sample,h.mask]

theorem Ready.low (h : Ready base s t) : Quic.HpCore.ARM64.bottom t = bottom s := by
  rw [Quic.HpCore.ARM64.bottom,h.held.sp]
  unfold stack bottom
  bv_omega

theorem Ready.bind (h : Ready base s t) (e : Entry os base s) (g : Grants os base s scope) :
    Quic.HpCore.ARM64.Entry os (childPC base) t ∧ Quic.HpCore.ARM64.Grants os (childPC base) t scope := by
  have k := h.held.stable.keep
  have same := fun a (ha : free s a) => h.held.stable.clearRead e ha
  have low : t.sp.toNat = s.sp.toNat-112 := by rw [h.held.sp,stackNat e]
  have room := e.room
  refine ⟨⟨h.pc,h.held.live,stackAlign e h.held.sp,by omega,?_,g.childEnd,hpImage g same,
    ?_,?_,?_,?_,?_,?_⟩,g.resources t ⟨h.held.sp,h.args,same,k.perm,k.readable⟩⟩
  · rw [h.low,h.args];exact e.buffers.child (by decide)
  · intro i hi
    have f := g.childFree _ hi
    refine ⟨?_,?_⟩
    · have := f.1;unfold stackFree at this;unfold Quic.HpCore.ARM64.stackFree;omega
    · rw [regEq,h.mask]
      exact fun hit => f.2 (e.buffers.maskTouch hit)
  · intro i j hi
    apply k.readable
    change s.mem.canRead (offset (Quic.HpCore.ARM64.bottom t) i) j = true
    rw [h.low];exact e.stackRead _ _ (by omega)
  · intro i j hi
    rw [Quic.MessageHash.ARM64.writable k]
    change s.mem.canWrite (offset (Quic.HpCore.ARM64.bottom t) i) j = true
    rw [h.low];exact e.stackWrite _ _ (by omega)
  · intro j n hi
    apply k.readable
    rw [regEq,h.key]
    change s.mem.canRead (atByte (atByte (reg s 0) 32) j) n = true
    rw [plus]
    exact e.keyRead _ _ (by omega)
  · intro j n hi
    apply k.readable
    rw [regEq,h.sample]
    change s.mem.canRead (atByte (atByte (reg s 4) 3368) j) n = true
    rw [plus]
    exact e.workRead _ _ (by omega)
  · intro j n hi
    rw [Quic.MessageHash.ARM64.writable k]
    rw [regEq,h.mask]
    change s.mem.canWrite (atByte (atByte (reg s 4) 3384) j) n = true
    rw [plus]
    exact e.workWrite _ _ (by omega)

end Quic.Unprotect.ARM64
