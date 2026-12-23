import Proofs.QuicUnprotectARM64Test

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

structure Checked (base : Address) (s t : State) : Prop where
  pc : t.pc = base+68
  live : t.status = .Running
  sp : t.sp = stack s
  key : reg t 19 = reg s 0
  buf : reg t 20 = reg s 1
  pn : reg t 21 = reg s 2
  work : reg t 24 = reg s 4
  fixed : Local s t.mem

def Reject (base : Address) (s t : State) :=
  Written base s t ∧ reg t 0 = 3 ∧ Local s t.mem

local instance (p : Args) : Decidable p.fits := by unfold Args.fits; infer_instance

def guardLog (base : Address) (s : State) :=
  [(⟨base+56,4,[]⟩ : Event)] ++
    if (reg s 3).toNat < 20 then [] else [⟨base+60,4,[]⟩,⟨base+64,4,[]⟩]

theorem guardPath (e : Entry os base s) (h : Tested base s t) :
    ∃ u, Path (win os) base t (guardLog base s) u ∧
      (if (pointers s).fits then Checked base s u else Reject base s u) := by
  have code := h.fixed.code e
  have p := one (k:=14) (s:=t) code (by decide) h.pc h.live (dec14 (win os)) (op14_eq _ _)
  unfold guardLog
  rw [op14,h.short] at p
  by_cases short : (reg s 3).toNat < 20
  · have no : ¬(reg s 2).toNat + 20 ≤ (reg s 3).toNat := by omega
    simp only [short,decide_true,if_true,h.pc,BitVec.add_assoc] at p
    simp only [if_pos short,if_neg (show ¬(pointers s).fits from no)]
    exact ⟨_,p,⟨rfl,h.live,h.sp,h.fixed.stable⟩,h.status,h.fixed⟩
  rw [if_neg short]
  simp only [short,decide_false,Bool.false_eq_true,if_false,h.pc,BitVec.add_assoc] at p
  let v := {t with pc := base+60}
  have m := one (k:=15) (s:=v) code (by decide) rfl h.live (dec15 (win os)) (op15_eq _ _)
  let z := op15 v
  have pc : z.pc = base+64 := by change base+60+4 = _;rw [BitVec.add_assoc];rfl
  have q := one (k:=16) (s:=z) code (by decide) pc h.live (dec16 (win os)) (op16_eq _ _)
  have bad : ConditionHolds .HI z.pstate = decide (¬(reg s 2).toNat + 20 ≤ (reg s 3).toNat) := by
    change ConditionHolds .HI (AddWithCarry64 (reg t 21) (~~~(reg t 9)) true).2 = _
    rw [compareHI,h.pn,h.room,BitVec.toNat_sub_of_le (show (20 : Address).toNat ≤ _ from Nat.le_of_not_lt short)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,show (20 : Address).toNat = 20 by decide];omega
  rw [op16,bad] at q
  by_cases fit : (reg s 2).toNat + 20 ≤ (reg s 3).toNat
  · simp only [if_pos (show (pointers s).fits from fit)]
    simp only [fit,not_true_eq_false,decide_false,Bool.false_eq_true,if_false,pc,BitVec.add_assoc] at q
    exact ⟨_,p.trans (m.trans q),rfl,h.live,h.sp,h.key,h.buf,h.pn,h.work,h.fixed⟩
  · simp only [if_neg (show ¬(pointers s).fits from fit)]
    simp only [fit,not_false_eq_true,decide_true,if_true,pc,BitVec.add_assoc] at q
    exact ⟨_,p.trans (m.trans q),⟨rfl,h.live,h.sp,h.fixed.stable⟩,h.status,h.fixed⟩

end Quic.Unprotect.ARM64
