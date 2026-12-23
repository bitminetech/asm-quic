import Proofs.QuicUnprotectGather
import Proofs.QuicInstallKeysRISCV64Ready
import Proofs.QuicUnprotectRISCV64Width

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
theorem At.upper5 (h : At p base s t off) (e : Entry p base s perm)
    (site : Certified off 2 (.UTYPE (1,r 5,.LUI))) :
    let u := set t (offset base (off+2)) 5 4096
    Path base t [observe (offset base off) off t] u ∧ At p base s u (off+2) := by
  apply h.setReg e site
  change (execute_UTYPE 1 (r 5) .LUI).run _ = _
  simp only [execute_UTYPE,run_bind,run_pure]
  erw [xregWrite _ 5 (valid _ (by decide)) _]
  rfl


structure Pointed (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  pos : At p base s t 224
  sp : HasWord t 2 (stack s)
  packet : HasWord t 18 (buf s)
  off : HasWord t 19 (pn s)
  scratch : HasWord t 22 (work s)
  width : HasWord t 24 (size (pointers s) (view p s).byteAt)
  dst : HasWord t 10 (pointers s).hp.sample
  count : HasWord t 11 (pointers s).count
  mask : HasWord t 12 (pointers s).hp.mask
  slots : Slots p s t
  masked : Masked (bottom s) 1824 (pointers s) (view p s).byteAt (view p t).byteAt

def pointLog (base : Address) :=
  [quiet base 200,quiet base 202,quiet base 206,quiet base 210,quiet base 214,quiet base 216,quiet base 220]

theorem pointPath (e : Entry p base s perm) (h : Sized p base s t) :
    ∃ u, Path base t (pointLog base) u ∧ Pointed p base s u := by
  obtain ⟨p200,a202⟩ := h.pos.upper5 e site200
  obtain ⟨p202,a206⟩ := a202.addi e (written a202 (by decide)) (.inr (valid 5 (by decide)))
    5 (valid 5 (by decide)) (-728) site202
  obtain ⟨p206,a210⟩ := a206.addReg e (carried a206 (carried a202 h.scratch (by decide)) (by decide))
    (written a206 (by decide)) (.inr (valid 22 (by decide))) (.inr (valid 5 (by decide)))
    10 (valid 10 (by decide)) site206
  obtain ⟨p210,a214⟩ := a210.addi e (written a210 (by decide)) (.inr (valid 10 (by decide)))
    11 (valid 11 (by decide)) 8 site210
  obtain ⟨p214,a216⟩ := a214.upper5 e site214
  obtain ⟨p216,a220⟩ := a216.addi e (written a216 (by decide)) (.inr (valid 5 (by decide)))
    5 (valid 5 (by decide)) (-712) site216
  obtain ⟨p220,a224⟩ := a220.addReg e (carried a220 (carried a216 (carried a214 (carried a210 (carried a206 (carried a202 h.scratch (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide))
    (written a220 (by decide)) (.inr (valid 22 (by decide))) (.inr (valid 5 (by decide)))
    12 (valid 12 (by decide)) site220
  exact ⟨_,(p200.trans (p202.trans (p206.trans (p210.trans (p214.trans (p216.trans p220)))))),a224,
    (carried a224 (carried a220 (carried a216 (carried a214 (carried a210 (carried a206 (carried a202 h.sp (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)),
    (carried a224 (carried a220 (carried a216 (carried a214 (carried a210 (carried a206 (carried a202 h.packet (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)),
    (carried a224 (carried a220 (carried a216 (carried a214 (carried a210 (carried a206 (carried a202 h.off (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)),
    (carried a224 (carried a220 (carried a216 (carried a214 (carried a210 (carried a206 (carried a202 h.scratch (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)),
    (carried a224 (carried a220 (carried a216 (carried a214 (carried a210 (carried a206 (carried a202 h.width (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)),
    (carried a224 (carried a220 (carried a216 (carried a214 (written a210 (by decide)) (by decide)) (by decide)) (by decide)) (by decide)),
    (carried a224 (carried a220 (carried a216 (written a214 (by decide)) (by decide)) (by decide)) (by decide)),
    (written a224 (by decide)),h.slots,h.masked⟩

end Quic.Unprotect.RISCV64
