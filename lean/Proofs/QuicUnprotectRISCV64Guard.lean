import Proofs.QuicUnprotectRISCV64Test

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

structure Checked (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  pos : At p base s t 54
  sp : HasWord t 2 (stack s)
  key : HasWord t 9 (keys s)
  packet : HasWord t 18 (buf s)
  off : HasWord t 19 (pn s)
  scratch : HasWord t 22 (work s)
  slots : Slots p s t
  init : Native.Initialized t
  same : ∀ a, ¬within (stack s) 128 a → (view p t).byteAt a = (view p s).byteAt a

def Reject (p : Placement) (base : Address) (s t : RAMMachine) :=
  Written p base s t 3 ∧
  ∀ a, ¬within (stack s) 128 a → (view p t).byteAt a = (view p s).byteAt a

local instance (d : Args) : Decidable d.fits := by unfold Args.fits; infer_instance

def guardLog (base : Address) (s : RAMMachine) :=
  [quiet base 42] ++ if (total s).toNat < 20 then [] else [quiet base 46,quiet base 50]

theorem initializedSkip {d : Address} (h : Native.Initialized t) :
    Native.Initialized (skipped t d) := by
  unfold skipped stage
  repeat apply Native.initialized_put
  exact h

theorem guardPath (e : Entry p base s perm) (h : Tested p base s t) :
    ∃ u, Path base t (guardLog base s) u ∧
      (if (pointers s).fits then Checked p base s u else Reject p base s u) := by
  obtain ⟨p42,a⟩ := h.pos.bltu (dest:=330) e h.length (.inr (valid 20 (by decide)))
    h.minimum (.inr (valid 5 (by decide))) 288 site42
    (by unfold offset;rw [BitVec.add_assoc];rfl) (by decide)
  unfold guardLog
  have low : (20 : Address).toNat = 20 := by decide
  rw [low] at p42 a
  by_cases short : (total s).toNat < 20
  · have no : ¬(pointers s).fits := by
      change ¬(pn s).toNat + 20 ≤ (total s).toNat
      omega
    simp only [short,decide_true,if_true] at p42 a
    simp only [if_pos short,if_neg no]
    exact ⟨_,p42,⟨a,h.sp.jump,h.status.jump,h.slots⟩,h.same⟩
  rw [if_neg short]
  simp only [short,decide_false,Bool.false_eq_true,if_false] at p42 a
  obtain ⟨p46,b⟩ := a.addi e h.length.skip (.inr (valid 20 (by decide)))
    5 (valid 5 (by decide)) (-20) site46
  have sub : total s + sign_extend (m:=64) (-20 : BitVec 12) = total s-20 := by
    rw [BitVec.sub_eq_add_neg];rfl
  rw [sub] at p46 b
  obtain ⟨p50,c⟩ := b.bltu (dest:=330) e (written b (by decide)) (.inr (valid 5 (by decide)))
    (carried b h.off.skip (by decide)) (.inr (valid 19 (by decide))) 280 site50
    (by unfold offset;rw [BitVec.add_assoc];rfl) (by decide)
  have bad : (total s-20).toNat < (pn s).toNat ↔ ¬(pointers s).fits := by
    change _ ↔ ¬(pn s).toNat + 20 ≤ (total s).toNat
    rw [BitVec.toNat_sub_of_le (show (20 : Address).toNat ≤ _ from Nat.le_of_not_lt short),low]
    omega
  by_cases fit : (pointers s).fits
  · have ok := mt bad.mp (fun g => g fit)
    simp only [ok,decide_false,Bool.false_eq_true,if_false] at p50 c
    simp only [if_pos fit]
    exact ⟨_,p42.trans (p46.trans p50),c,
      (carried b h.sp.skip (by decide)).skip,(carried b h.key.skip (by decide)).skip,
      (carried b h.packet.skip (by decide)).skip,(carried b h.off.skip (by decide)).skip,
      (carried b h.scratch.skip (by decide)).skip,h.slots,
      initializedSkip (initializedSet (initializedSkip h.init)),h.same⟩
  · simp only [bad.mpr fit,decide_true,if_true] at p50 c
    simp only [if_neg fit]
    exact ⟨_,p42.trans (p46.trans p50),⟨c,(carried b h.sp.skip (by decide)).jump,
      (carried b h.status.skip (by decide)).jump,h.slots⟩,h.same⟩

end Quic.Unprotect.RISCV64
