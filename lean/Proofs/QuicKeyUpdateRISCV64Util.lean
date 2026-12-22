import Proofs.QuicKeyUpdateRISCV64Scratch
noncomputable section
namespace Quic.KeyUpdate.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.KeyUpdate.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {w : RAMMachine}


variable {x y : RAMMachine} {off : Nat}


variable {k : Nat} {z w : Address}

theorem Resident.setReg (h : Resident p base s t) (ne : xreg k ≠ .x2) (ne' : xreg k ≠ .x9)
    (f : Frame s (set t z k w) (writes p s)) : Resident p base s (set t z k w) :=
  h.move rfl (h.sp.keep ne.symm) (h.owner.keep ne'.symm)
    (Native.initialized_put (Native.initialized_put (Native.initialized_put h.init _ _) _ _) _ _) f

theorem Resident.jump (h : Resident p base s t)
    (f : Frame s (jumped t z w) (writes p s)) : Resident p base s (jumped t z w) :=
  h.move rfl h.sp.jump h.owner.jump
    (Native.initialized_put (Native.initialized_put (Native.initialized_put h.init _ _) _ _) _ _) f

theorem Resident.skip (h : Resident p base s t)
    (f : Frame s (skipped t z) (writes p s)) : Resident p base s (skipped t z) :=
  h.move rfl h.sp.skip h.owner.skip
    (Native.initialized_put (Native.initialized_put h.init _ _) _ _) f

theorem Resident.invoked (h : Resident p base s t) (pos : At p base s t off)
    (ra : Nat) (even : ra % 2 = 0) (fit : ra < 426) (target : Address) :
    Prepared p base s (RISCV64.invoked base target ra t) ra := by
  refine ⟨h.move rfl (invokedWord h.sp (by decide)) (invokedWord h.owner (by decide)) ?_ ?_,
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _),even,fit⟩
  · unfold RISCV64.invoked stage
    repeat apply Native.initialized_put
    exact h.init
  · exact frame_put (frame_put (frame_put (stageFrame pos _) .nextPC _ rfl) .x1 _ rfl) .PC _ rfl

theorem reg9 (h : HasWord t 9 w) : reg t .x9 = w := by
  change t.regs.get? .x9 = some w at h
  simp [reg,h]
theorem reg19 (h : HasWord t 19 w) : reg t .x19 = w := by
  change t.regs.get? .x19 = some w at h
  simp [reg,h]

end Quic.KeyUpdate.RISCV64
