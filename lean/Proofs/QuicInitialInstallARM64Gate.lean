import Proofs.QuicInitialInstallArea
import Expected.QuicInitialInstallARM64Grants
import Proofs.QuicInitialInstallARM64Launch
namespace Quic.InitialInstall.ARM64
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


open Quic.ExpandLabel (collect_eq)

theorem Issued.source (h : Issued base s t) : Quic.InitialDerive.ARM64.reg t 1 = reg s 0 := h.cid
theorem Issued.output (h : Issued base s t) : Quic.InitialDerive.ARM64.reg t 0 = spot s 1904 := h.dst

theorem Issued.low (h : Issued base s t) : Quic.InitialDerive.ARM64.bottom t = bottom s := by
  unfold Quic.InitialDerive.ARM64.bottom
  rw [h.sp];unfold spot atByte bottom;bv_omega

theorem Issued.args (h : Issued base s t) : Quic.InitialDerive.ARM64.pointers (childPC base) t = child (pointers base s) (spot s 1904) := by
  unfold Quic.InitialDerive.ARM64.pointers pointers child
  rw [h.output,h.source]

theorem Issued.same (h : Issued base s t) (e : Entry os base s) (a : Address)
    (away : ¬within (bottom s) 2112 a) : t.mem.read8 a = s.mem.read8 a := by
  simp only [Memory.read8,h.fixed.unchanged _ (e.off.mpr away)]

theorem Issued.length (h : Issued base s t) (e : Entry os base s) : Quic.InitialDerive.ARM64.count t = count s := by
  unfold Quic.InitialDerive.ARM64.count count
  rw [h.source]
  apply congrArg BitVec.toNat
  apply read64_agrees
  intro j hj
  exact h.fixed.unchanged _ (e.off.mpr (e.buffers.cid.away (show j < 32 by omega)))

theorem Issued.free (h : Issued base s t) (e : Entry os base s) (away : free s a) :
    Quic.InitialDerive.ARM64.free t a := by
  have := e.room
  have sp : (spot s 1904).toNat = s.sp.toNat - 208 := by
    rw [spot,e.stack.index (by decide),e.low];omega
  unfold Quic.InitialDerive.ARM64.free Quic.InitialDerive.ARM64.stackFree
  rw [h.sp,h.output]
  have f := away.1
  unfold stackFree at f
  unfold within
  constructor <;> omega

theorem Issued.entry (h : Issued base s t) (e : Entry os base s) (g : Grants os base s)
    (ok : count s ≤ 20) : Quic.InitialDerive.ARM64.Entry os (childPC base) t ∧ Quic.InitialDerive.ARM64.Grants os (childPC base) t := by
  have keep := h.fixed.stable.keep
  obtain ⟨image,copy,resources⟩ := g.resources t ⟨h.sp,h.output,h.source,keep,h.fixed.unchanged⟩
  have room := e.room
  have sp : t.sp.toNat = s.sp.toNat - 208 := by
    rw [h.sp,spot,e.stack.index (by decide),e.low];omega
  have al := spMod e
  refine ⟨⟨h.pc,h.live,aligned (by omega),by omega,?_,g.childEnd,image,
    fun i hi => h.free e (g.childFree i hi),g.copyExtent,copy,fun i hi => h.free e (g.copyFree i hi),
    ?_,?_,?_,e.poolAligned,?_,?_,by rw [h.length e];exact ok,?_,?_,?_⟩,resources⟩
  · rw [h.low,h.args]
    exact e.buffers.childArea e.stack (by decide) (by decide)
  · intro i k fit
    rw [show t.sp-1904 = s.sp-2112 from h.low]
    exact keep.readable _ _ (e.stackRead i k (by omega))
  · intro i k fit
    rw [show t.sp-1904 = s.sp-2112 from h.low,Quic.MessageHash.ARM64.writable keep]
    exact e.stackWrite i k (by omega)
  · refine Eq.trans (collect_eq ?_) e.literal
    intro i hi
    exact h.same e _ (e.buffers.pool.away hi)
  · rw [h.source];exact e.cidAligned
  · rw [h.output];exact e.stack.mod8 (by decide) (by decide)
  · rw [h.source]
    exact fun i k fit => keep.readable _ _ (e.cidRead i k fit)
  · exact fun i k fit => keep.readable _ _ (e.poolRead i k fit)
  · intro i k fit
    rw [h.output,Quic.MessageHash.ARM64.writable keep]
    unfold spot
    rw [show offset (atByte (bottom s) 1904) i = offset (bottom s) (1904+i) from plus _ _ _]
    exact e.stackWrite _ _ (by omega)

#print axioms Issued.entry
end Quic.InitialInstall.ARM64
