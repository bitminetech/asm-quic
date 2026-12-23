import Proofs.QuicUnprotectRISCV64Guard
import Proofs.QuicUnprotectLow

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


theorem At.upper (h : At p base s t off) (e : Entry p base s perm)
    (site : Certified off 2 (.UTYPE (1,r 6,.LUI))) :
    let u := set t (offset base (off+2)) 6 4096
    Path base t [observe (offset base off) off t] u ∧ At p base s u (off+2) := by
  apply h.setReg e site
  change (execute_UTYPE 1 (r 6) .LUI).run _ = _
  simp only [execute_UTYPE,run_bind,run_pure]
  erw [xregWrite _ 6 (valid _ (by decide)) _]
  rfl

structure Held (p : Placement) (s t : RAMMachine) : Prop where
  sp : HasWord t 2 (stack s)
  key : HasWord t 9 (keys s)
  packet : HasWord t 18 (buf s)
  off : HasWord t 19 (pn s)
  scratch : HasWord t 22 (work s)
  slots : Slots p s t
  init : Native.Initialized t
  same : ∀ a, ¬within (stack s) 128 a → (view p t).byteAt a = (view p s).byteAt a
  dst : HasWord t 10 (pointers s).hp.sample
  src : HasWord t 11 (pointers s).source

def countLog (base : Address) := [quiet base 54,quiet base 56,quiet base 60,
  quiet base 64,quiet base 68,quiet base 70]

theorem countPath (e : Entry p base s perm) (h : Checked p base s t) :
    ∃ u, Path base t (countLog base) u ∧ At p base s u 72 ∧ Held p s u ∧ HasWord u 12 16 := by
  obtain ⟨p54,a56⟩ := h.pos.upper e site54
  obtain ⟨p56,a60⟩ := a56.addi e (written a56 (by decide)) (.inr (valid 6 (by decide)))
    6 (valid 6 (by decide)) (-728) site56
  obtain ⟨p60,a64⟩ := a60.addReg e (carried a60 (carried a56 h.scratch (by decide)) (by decide))
    (written a60 (by decide)) (.inr (valid 22 (by decide))) (.inr (valid 6 (by decide)))
    10 (valid 10 (by decide)) site60
  obtain ⟨p64,a68⟩ := a64.addReg e (carried a64 (carried a60 (carried a56 h.packet (by decide)) (by decide)) (by decide))
    (carried a64 (carried a60 (carried a56 h.off (by decide)) (by decide)) (by decide))
    (.inr (valid 18 (by decide))) (.inr (valid 19 (by decide))) 11 (valid 11 (by decide)) site64
  obtain ⟨p68,a70⟩ := a68.addi e (written a68 (by decide)) (.inr (valid 11 (by decide)))
    11 (valid 11 (by decide)) 4 site68
  obtain ⟨p70,a72⟩ := a70.addi e (zero _) (.inl rfl) 12 (valid 12 (by decide)) 16 site70
  exact ⟨_,(p54.trans (p56.trans (p60.trans (p64.trans (p68.trans p70))))),a72,⟨
    (carried a72 (carried a70 (carried a68 (carried a64 (carried a60 (carried a56 h.sp (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)),
    (carried a72 (carried a70 (carried a68 (carried a64 (carried a60 (carried a56 h.key (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)),
    (carried a72 (carried a70 (carried a68 (carried a64 (carried a60 (carried a56 h.packet (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)),
    (carried a72 (carried a70 (carried a68 (carried a64 (carried a60 (carried a56 h.off (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)),
    (carried a72 (carried a70 (carried a68 (carried a64 (carried a60 (carried a56 h.scratch (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)),
    h.slots,(initializedSet (initializedSet (initializedSet (initializedSet (initializedSet (initializedSet h.init)))))),h.same,
    (carried a72 (carried a70 (carried a68 (written a64 (by decide)) (by decide)) (by decide)) (by decide)),
    (carried a72 (written a70 (by decide)) (by decide))⟩,written a72 (by decide)⟩

end Quic.Unprotect.RISCV64
