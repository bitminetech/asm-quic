import Proofs.QuicStreamResetLocalBits
import Proofs.QuicStreamResetLocalRISCV64Record
import Proofs.QuicStreamResetLocalGeometry
import Expected.QuicStreamResetLocalRISCV64Entry

noncomputable section

namespace Quic.StreamResetLocal.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamResetLocal.Registered

open Quic.HeapAlloc (Heap Write readLE)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)

set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false

variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine} {p : Buffers}

theorem branchMask (e : Loaded l a) (ctl : Control a s) {off target : Nat}
    (pc : At (a := a) l s off) (pointer : HasWord s 13 (streamPtr a)) (f : Address)
    (word : HasWord s 5 f) (mask : Address) (masked : HasWord s 6 mask)
    (site : off ∈ rvSites) (imm : BitVec 13)
    (encoding : expand (instructionAt off) = .BTYPE (imm,r 0,r 6,.BNE))
    (dest : BitVec.ofNat 64 off + sign_extend (m := 64) imm = BitVec.ofNat 64 target)
    (even : target % 2 = 0)
    (ev : observe (address l.actualEntry off) off s = event (buffers a) off) :
    ∃ t, Steps l.actualEntry [event (buffers a) off] s t ∧
      At (a := a) l t (if mask ≠ 0 then target else off + instructionWidth off) ∧
      Control a t ∧ HasWord t 13 (streamPtr a) ∧ HasWord t 5 f ∧ current a t = current a s := by
  have step := one_branch (lhs := 6) (rhs := 0) (target := target) e pc site
    .ne imm mask 0 (by decide) (by decide) masked (by rfl) encoding
    (pc_relative _ _ dest) even
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,ev] at step
  by_cases h : mask ≠ 0
  · rw [if_pos h,if_pos h] at step
    rw [if_pos h]
    exact ⟨_,step.1,step.2,⟨jump_keeps ctl.sp (by decide) (by decide),
      jump_keeps ctl.state (by decide) (by decide),jump_keeps ctl.offset (by decide) (by decide),
      ctl.link,ctl.memory⟩,jump_keeps pointer (by decide) (by decide),
      jump_keeps word (by decide) (by decide),rfl⟩
  · rw [if_neg h,if_neg h] at step
    rw [if_neg h]
    exact ⟨_,step.1,step.2,⟨skip_keeps ctl.sp (by decide) (by decide),
      skip_keeps ctl.state (by decide) (by decide),skip_keeps ctl.offset (by decide) (by decide),
      ctl.link,ctl.memory⟩,skip_keeps pointer (by decide) (by decide),
      skip_keeps word (by decide) (by decide),rfl⟩

end Quic.StreamResetLocal.RISCV64
