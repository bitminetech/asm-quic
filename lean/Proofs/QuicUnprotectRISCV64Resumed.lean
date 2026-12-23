import Proofs.QuicUnprotectRISCV64Bind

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





structure Resumed (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  pos : At p base s t 170
  sp : HasWord t 2 (stack s)
  zero : HasWord t 10 0
  packet : HasWord t 18 (buf s)
  off : HasWord t 19 (pn s)
  scratch : HasWord t 22 (work s)
  slots : Slots p s t
  masked : Masked (bottom s) 1824 (pointers s) (view p s).byteAt (view p t).byteAt

theorem Ready.finish (h : Ready p base s t) (e : Entry p base s perm)
    {log} (run : Quic.HpCore.RISCV64.RunTo p (childPC base) t u perm log) :
    Resumed p base s u := by
  obtain ⟨_,pc,sp,nv,zero,frame,post⟩ := run
  rw [h.low,h.pointersEq] at post
  have recent : Frame t u (writes p s) :=
    ⟨frame.1,fun i free => frame.2 i (fun hit => free (h.widen hit))⟩
  have stackSafe (a : Address) (hit : within (stack s) 128 a) :
      (view p u).byteAt a = (view p t).byteAt a := by
    apply post.2
    · rw [within,bottomNat e]
      rw [within,stackNat e] at hit
      have := e.lower
      omega
    · exact fun x => (e.buffers.child (Nat.le_refl _)).mask.apart _ x (narrow e hit)
  refine ⟨⟨pc.trans (congrArg some h.linkEq),frame_trans h.frame recent⟩,sp.trans h.held.sp,zero,
    (nv 3 (by decide)).trans h.held.packet,(nv 4 (by decide)).trans h.held.off,
    (nv 7 (by decide)).trans h.held.scratch,?_,h.held.copied.masked e.buffers (by decide) post⟩
  intro j hj
  refine Eq.trans ?_ (h.held.slots j hj)
  apply mapped_agrees
  intro k hk
  apply stackSafe
  change within _ _ (atByte (atByte (stack s) (8*j)) k)
  rw [plus];exact (floor e).absolute (by omega)

theorem Ready.visible {a b : RAMMachine} (h : Ready p base s t) (g : Ready p base a b) (same : Public s a) :
    Quic.HpCore.RISCV64.Public t b := by
  simp only [Quic.HpCore.RISCV64.Public,h.stackEq,g.stackEq,h.args.1,g.args.1,h.args.2.1,g.args.2.1,
    h.args.2.2,g.args.2.2,h.linkEq,g.linkEq,stack,same.1,same.2.1,and_self]

#print axioms Ready.finish
end Quic.Unprotect.RISCV64
