import Proofs.QuicInitialInstallPrepared
import Proofs.QuicInitialInstallRISCV64Gate
noncomputable section
namespace Quic.InitialInstall.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InitialInstall.Registered
open Quic.HkdfExtract (atByte within)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


open Quic.HkdfExtract (plus)

theorem Issued.preserve (h : Issued p base s t) (e : Entry p base s perm)
    (post : Quic.InitialDerive.Post (bottom s) 2048 (child (pointers base s) (atByte (bottom s) 2160)) (count p s)
      (view p t).byteAt (view p u).byteAt) :
    Slots p s u := by
  intro j hj
  refine Eq.trans ?_ (h.slots j hj)
  apply mapped_agrees
  intro k hk
  let a := atByte (slot s j) k
  have addr : a = atByte (bottom s) (2048 + 8 * j + k) := by
    rw [← plus,← plus,stackAt];rfl
  have pos : a.toNat = (bottom s).toNat + (2048 + 8 * j + k) := by
    rw [addr,(total e).index (by omega)]
  apply post.frame a
  · unfold within;omega
  · rw [Quic.InitialDerive.size]
    change ¬within (atByte (bottom s) 2160) 96 a
    rw [within,(total e).index (by decide)]
    omega

structure Ready (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  pos : At p base s t 36
  sp : HasWord t 2 (stack s)
  connPtr : HasWord t 9 (conn s)
  slots : Slots p s t
  data : Prepared (bottom s) 2272 (pointers base s) (count p s) (view p s).byteAt (view p t).byteAt
    (atByte (bottom s) 2160) []

theorem ready (h : Issued p base s t) (e : Entry p base s perm)
    {log} (run : Quic.InitialDerive.RISCV64.RunTo p (childPC base) t u perm log) :
    Ready p base s u := by
  obtain ⟨_,_,_,_,_,_,_,_,pc,sp,regs,_,frame,post⟩ := run
  rw [h.low,h.args,h.length e] at post
  exact ⟨⟨pc.trans (congrArg some h.retEq),
    frame_trans h.frame (frame_weaken frame (fun _ => h.scope _))⟩,sp.trans h.sp,
    (regs 2 (by decide)).trans h.connPtr,h.preserve e post,
    prepared e.buffers (total e) (by decide) (by decide) e.length (h.unchanged e) post⟩

#print axioms ready
end Quic.InitialInstall.RISCV64
