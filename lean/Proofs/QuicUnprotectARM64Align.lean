import Proofs.QuicUnprotectARM64Stage
import Proofs.QuicUnprotectLow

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


def alignLog (base : Address) : List Event :=
  [⟨base+96,4,[]⟩,⟨base+100,4,[]⟩,⟨base+104,4,[]⟩]

theorem alignPath (e : Entry os base s) (h : Held s t) (pc : t.pc = base+96) :
    ∃ u, Path (win os) base t (alignLog base) u ∧ Held s u ∧
      u.pc = base + (if (pointers s).source.toNat % 8 = 0 then 108 else 124) := by
  let v24 := t
  have c24 := pc
  have code := h.fixed.code e
  have p24 := one (s:=v24) (k:=24) code (by decide) c24 h.live (dec24 (win os)) (op24_eq _ _)
  let v25 := op24 v24
  have c25 : v25.pc = base+100 := by
    change v24.pc+4 = _
    rw [c24,BitVec.add_assoc];rfl
  have p25 := one (s:=v25) (k:=25) code (by decide) c25 h.live (dec25 (win os)) (op25_eq _ _)
  let v26 := op25 v25
  have c26 : v26.pc = base+104 := by
    change v25.pc+4 = _
    rw [c25,BitVec.add_assoc];rfl
  have p26 := one (s:=v26) (k:=26) code (by decide) c26 h.live (dec26 (win os)) (op26_eq _ _)
  have flag : ConditionHolds .NE v26.pstate = decide ((pointers s).source.toNat % 8 ≠ 0) := by
    change (!(((reg t 0 ||| reg t 1) &&& 7#64) == 0#64)) = _
    apply Bool.eq_iff_iff.mpr
    rw [h.dst,h.src]
    simp [alignedPair _ _ (e.buffers.child (Nat.le_refl _)).sampleAligned]
  rw [op26,flag] at p26
  by_cases yes : (pointers s).source.toNat % 8 = 0
  · simp only [yes,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,if_false,c26,BitVec.add_assoc] at p26
    rw [if_pos yes]
    exact ⟨_,p24.trans (p25.trans p26),⟨h.live,h.sp,h.key,h.buf,h.pn,h.work,h.fixed,h.dst,h.src,h.count⟩,rfl⟩
  · simp only [ne_eq,yes,not_false_eq_true,decide_true,if_true,c26,BitVec.add_assoc] at p26
    rw [if_neg yes]
    exact ⟨_,p24.trans (p25.trans p26),⟨h.live,h.sp,h.key,h.buf,h.pn,h.work,h.fixed,h.dst,h.src,h.count⟩,rfl⟩

end Quic.Unprotect.ARM64
