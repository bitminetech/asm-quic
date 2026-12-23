import Proofs.QuicInitialInstallRISCV64Branch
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


variable {off k : Nat} {v x y : Address}

def called (t : RAMMachine) (fall dst : Address) :=
  put (put (put (stage t fall) .nextPC dst) .x1 fall) .PC dst

theorem At.call (h : At p base s t off) (e : Entry p base s perm)
    (imm : BitVec 21) (site : Certified off 4 (.JAL (imm,rx 1)))
    (eq : offset base off + imm.signExtend 64 = a)
    (al : a.toNat % 2 = 0) :
    let u := called t (offset base (off+4)) a
    Path base t [observe (offset base off) off t] u ∧
      u.regs.get? .PC = some a ∧ u.regs.get? .x1 = some (offset base (off+4)) ∧
      Frame s u (writes p s) := by
  have f := stageFrame h (offset base (off+4))
  have effect := jump_link imm _ _ (stagePC h (offset base (off+4))) (read_put _ _ _)
    (by rw [eq]; exact halfword_aligned_of_toNat _ al) (e.controls _ f).1
  rw [eq] at effect
  exact ⟨h.one e site a effect ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)),
    read_put _ _ _,(read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _),
    frame_put (frame_put (frame_put f .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

theorem HasWord.call (h : HasWord t k v) (diff : xreg k ≠ .x1) :
    HasWord (called t x y) k v := by
  simpa only [HasWord,called,stage,read_put_other _ _ _ _ (noPC k),
    read_put_other _ _ _ _ diff,read_put_other _ _ _ _ (noNext k)] using h

theorem initializedCall (h : Native.Initialized t) : Native.Initialized (called t x y) := by
  unfold called stage
  repeat apply Native.initialized_put
  exact h

end Quic.InitialInstall.RISCV64
