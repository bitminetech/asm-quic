import Proofs.QuicUnprotectARM64Bind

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


structure Resumed (base : Address) (s t : State) : Prop where
  pc : t.pc = base+188
  live : t.status = .Running
  sp : t.sp = stack s
  zero : reg t 0 = 0
  buf : reg t 20 = reg s 1
  pn : reg t 21 = reg s 2
  work : reg t 24 = reg s 4
  stable : Stable s t.mem
  masked : Masked (bottom s) 1728 (pointers s) s.mem.read8 t.mem.read8

theorem Ready.finish (h : Ready base s t) (e : Entry os base s)
    {log} (run : Quic.HpCore.ARM64.Preserving os (childPC base) t log) :
    ∃ u, Quic.HpCore.ARM64.RunTo os (childPC base) t u log ∧ Resumed base s u := by
  obtain ⟨u,exec,kept,cells⟩ := run
  refine ⟨u,exec,?_⟩
  obtain ⟨_,live,pc,sp,nv,zero,post⟩ := exec
  rw [h.low,h.args] at post
  have low : t.sp.toNat = s.sp.toNat-112 := by rw [h.held.sp,stackNat e]
  have room := e.room
  refine ⟨pc.trans h.lr,live,sp.trans h.held.sp,zero,(nv ⟨1,by decide⟩).trans h.held.buf,
    (nv ⟨2,by decide⟩).trans h.held.pn,(nv ⟨5,by decide⟩).trans h.held.work,
    ⟨h.held.stable.keep.trans kept,?_⟩,h.held.copied.masked e.buffers (by decide) post⟩
  intro a ha
  refine (cells a ?_).trans (h.held.stable.frame a ha)
  rw [Quic.HpCore.ARM64.free,regEq,h.mask]
  unfold Quic.HpCore.ARM64.stackFree
  rcases ha with f|saved
  · have := f.1;unfold stackFree at this
    exact ⟨by omega,fun hit => f.2 (e.buffers.maskTouch hit)⟩
  · exact ⟨by omega,fun hit => (e.buffers.child (Nat.le_refl _)).mask.apart _ hit (by rw [within,e.low];omega)⟩

theorem Ready.visible {x y : State} (h : Ready base s t) (g : Ready base x y) (same : Public s x) :
    Quic.HpCore.ARM64.Public t y := by
  simp only [Quic.HpCore.ARM64.Public,regEq,h.held.sp,g.held.sp,h.key,g.key,h.sample,g.sample,h.mask,g.mask,
    h.lr,g.lr,stack,same.1,same.2.1,and_self]

#print axioms Ready.finish
end Quic.Unprotect.ARM64
