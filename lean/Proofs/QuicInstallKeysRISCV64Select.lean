import Proofs.QuicInstallKeysRISCV64Start
noncomputable section
namespace Quic.InstallKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InstallKeys.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine} {k : Direction} {done : List UInt8}


open Quic.HeapFree.RISCV64 (Condition)

def selectLog (base r : Address) :=
  [quiet base 50] ++ if r = 0 then [quiet base 54,quiet base 56] else []

theorem selectPath (e : Entry p base s perm) (h : Pending p base s t) :
    ∃ u, Path base t (selectLog base (role (pointers base s) (view p s).byteAt)) u ∧
      Held p base s u [] ∧ At p base s u 58 ∧ HasWord u 20 (selected p s .rx) := by
  have fork := h.pos.branch (dest:=58) e h.roleValue (.inr (valid 5 (by decide))) (zero t)
    (.inl rfl) .ne 8 site50 (by rw [offset,offset,BitVec.add_assoc];rfl) (by decide)
  by_cases z : role (pointers base s) (view p s).byteAt = 0
  · have test : Condition.holds .ne (role (pointers base s) (view p s).byteAt) 0 = false := by
      simp [Condition.holds,z]
    simp only [test,Bool.false_eq_true,if_false,if_true] at fork
    obtain ⟨path,pos⟩ := fork
    have rx : selected p s .rx = server s := by
      change choose (role (pointers base s) (view p s).byteAt) (client s) (server s) .rx = _
      simp only [choose,if_pos z]
    have tx : selected p s .tx = client s := by
      change choose (role (pointers base s) (view p s).byteAt) (client s) (server s) .tx = _
      simp only [choose,if_pos z]
    rw [selectLog,if_pos z,rx]
    obtain ⟨l,a⟩ := pos.move e h.right.skip (valid 12 (by decide)) 20 (valid 20 (by decide)) site54
    obtain ⟨r,c⟩ := a.move e (h.left.skip.keep (by decide)) (valid 11 (by decide)) 21
      (valid 21 (by decide)) site56
    refine ⟨_,path.trans (l.trans r),⟨(h.sp.skip.keep (by decide)).keep (by decide),
      (h.space.skip.keep (by decide)).keep (by decide),?_,?_,h.slots,h.progress⟩,c,?_⟩
    · rw [tx]; exact wrote _ _ _ _ (by decide)
    · unfold set skipped stage
      repeat apply Native.initialized_put
      exact h.init
    · refine HasWord.keep ?_ (by decide)
      exact wrote _ _ _ _ (by decide)
  · have test : Condition.holds .ne (role (pointers base s) (view p s).byteAt) 0 = true := by
      simp [Condition.holds]; exact z
    simp only [test,Bool.false_eq_true,if_false,if_true] at fork
    obtain ⟨path,pos⟩ := fork
    have rx : selected p s .rx = client s := by
      change choose (role (pointers base s) (view p s).byteAt) (client s) (server s) .rx = _
      simp only [choose,if_neg z]
    have tx : selected p s .tx = server s := by
      change choose (role (pointers base s) (view p s).byteAt) (client s) (server s) .tx = _
      simp only [choose,if_neg z]
    rw [selectLog,if_neg z,rx]
    refine ⟨_,path,⟨h.sp.jump,h.space.jump,?_,?_,h.slots,h.progress⟩,pos,h.rx.jump⟩
    · rw [tx]; exact h.tx.jump
    · unfold jumped stage
      repeat apply Native.initialized_put
      exact h.init

end Quic.InstallKeys.RISCV64
