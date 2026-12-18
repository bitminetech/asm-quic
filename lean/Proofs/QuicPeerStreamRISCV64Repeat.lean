import Proofs.QuicPeerStreamRISCV64Bump

noncomputable section
namespace Quic.PeerStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

variable {m : Bytes} {i : Nat}

def repeatTestLog (p : Buffers) : List Event :=
  [⟨p.entry + 160, 4, []⟩]

theorem repeatTest (e : Loaded load a) (c : Shifted a m s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 160))
    (bit : HasWord s 18 (BitVec.ofNat 64 (initiator a.input))) (limit : HasWord s 19 (BitVec.ofNat 64 (ordinal a.input)))
    (cur : HasWord s 20 (BitVec.ofNat 64 i)) (zero : HasWord s 10 (0)) (bound : i ≤ 2^60) :
    ∃ t, Runs a (repeatTestLog (buffers a)) s t ∧ Shifted a m t ∧
      t.regs.get? .PC = some (address (buffers a).entry (if i ≤ ordinal a.input then 132 else 164)) ∧
      HasWord t 18 (BitVec.ofNat 64 (initiator a.input)) ∧ HasWord t 19 (BitVec.ofNat 64 (ordinal a.input)) ∧
      HasWord t 20 (BitVec.ofNat 64 i) ∧ HasWord t 10 (0) := by
  have cmp : (BitVec.ofNat 64 i).toNat ≤ (BitVec.ofNat 64 (ordinal a.input)).toNat ↔ i ≤ ordinal a.input := by
    have := ordinalBound a.input
    simp only [BitVec.toNat_ofNat]
    omega
  have p59 := c.atPC e (off := 160) pc
  have br := one_branch e p59 (by decide) (lhs := 19) (rhs := 20) (target := 132)
    .ge (-28) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) limit cur rfl (pc_relative _ _ rfl) (by decide)
  by_cases h : i ≤ ordinal a.input
  · have run := br
    simp only [Quic.HeapFree.RISCV64.Condition.holds,cmp,h,decide_true,decide_false,Bool.false_eq_true,if_true,if_false] at run
    let u := jumpStep load.actualEntry 160 s (address load.actualEntry 132)
    have atV : At (a := a) load u 132 := run.2
    refine ⟨u,?_,⟨c.frame.mem atV.frame rfl,c.view,c.spill,
      jump_keeps c.sp (by decide) (by decide),jump_keeps c.state (by decide) (by decide),jump_keeps c.output (by decide) (by decide),jump_keeps c.conn (by decide) (by decide),c.owner⟩,?_,
      jump_keeps bit (by decide) (by decide),jump_keeps limit (by decide) (by decide),jump_keeps cur (by decide) (by decide),jump_keeps zero (by decide) (by decide)⟩
    · have path := run.1
      simp only [observe,e.width] at path
      unfold repeatTestLog
      rw [e.entry]; exact path
    · rw [e.entry,if_pos h]; exact atV.pc
  · have run := br
    simp only [Quic.HeapFree.RISCV64.Condition.holds,cmp,h,decide_true,decide_false,Bool.false_eq_true,if_true,if_false] at run
    let u := skipStep load.actualEntry 160 s
    have atV : At (a := a) load u 164 := run.2
    refine ⟨u,?_,⟨c.frame.mem atV.frame rfl,c.view,c.spill,
      skip_keeps c.sp (by decide) (by decide),skip_keeps c.state (by decide) (by decide),skip_keeps c.output (by decide) (by decide),skip_keeps c.conn (by decide) (by decide),c.owner⟩,?_,
      skip_keeps bit (by decide) (by decide),skip_keeps limit (by decide) (by decide),skip_keeps cur (by decide) (by decide),skip_keeps zero (by decide) (by decide)⟩
    · have path := run.1
      simp only [observe,e.width] at path
      unfold repeatTestLog
      rw [e.entry]; exact path
    · rw [e.entry,if_neg h]; exact atV.pc

end Quic.PeerStream.RISCV64
