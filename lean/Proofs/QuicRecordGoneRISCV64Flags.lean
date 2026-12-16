import Proofs.QuicRecordGoneBits
import Proofs.QuicRecordGoneRISCV64Clear
import Proofs.QuicRecordGoneGeometry

noncomputable section
namespace Quic.RecordGone.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RecordGone.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

theorem one_slli {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off src dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (known : ReadableReg src) (writes : WritesReg dst) (v : Address) (has : HasWord s src v)
    (imm : BitVec 6)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .SHIFTIOP (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), .SLLI)) :
    Steps load.actualEntry [observe (address load.actualEntry off) off s] s
        (regStep load.actualEntry off s dst (v <<< imm.toNat)) ∧
      At (a := a) load (regStep load.actualEntry off s dst (v <<< imm.toNat)) (off + instructionWidth off) := by
  apply one_reg entry h site writes
  unfold executeLeaf execute
  rw [encoding]
  have r1 := stage_reads load.actualEntry off src _ known has
  simp only [execute_SHIFTIOP,run_bind,r1,run_pure]
  have count : Sail.BitVec.extractLsb imm ((↑Functions.log2_xlen : Int) - 1).toNat 0 = imm :=
    BitVec.extractLsb'_eq_self
  rw [count]
  erw [show Sail.shift_bits_left v imm = v <<< imm.toNat from rfl]
  rw [xregWrite _ dst writes]
  rfl

theorem one_srli {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off src dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (known : ReadableReg src) (writes : WritesReg dst) (v : Address) (has : HasWord s src v)
    (imm : BitVec 6)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .SHIFTIOP (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), .SRLI)) :
    Steps load.actualEntry [observe (address load.actualEntry off) off s] s
        (regStep load.actualEntry off s dst (v >>> imm.toNat)) ∧
      At (a := a) load (regStep load.actualEntry off s dst (v >>> imm.toNat)) (off + instructionWidth off) := by
  apply one_reg entry h site writes
  unfold executeLeaf execute
  rw [encoding]
  have r1 := stage_reads load.actualEntry off src _ known has
  simp only [execute_SHIFTIOP,run_bind,r1,run_pure]
  have count : Sail.BitVec.extractLsb imm ((↑Functions.log2_xlen : Int) - 1).toNat 0 = imm :=
    BitVec.extractLsb'_eq_self
  rw [count]
  erw [xregWrite _ dst writes]
  rfl

theorem one_andi {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off src dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (known : ReadableReg src) (writes : WritesReg dst) (v : Address) (has : HasWord s src v)
    (imm : BitVec 12)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .ITYPE (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), .ANDI)) :
    Steps load.actualEntry [observe (address load.actualEntry off) off s] s
        (regStep load.actualEntry off s dst (v &&& sign_extend (m := 64) imm)) ∧
      At (a := a) load (regStep load.actualEntry off s dst (v &&& sign_extend (m := 64) imm)) (off + instructionWidth off) := by
  apply one_reg entry h site writes
  unfold executeLeaf execute
  rw [encoding]
  simp only [run_bind,run_pure,execute_ITYPE,stage_reads _ _ _ _ known has]
  erw [xregWrite _ dst writes]
  rfl


def flagsWord (a : Invocation) := packed a >>> (24 : Nat)

structure Flagged (a : Invocation) (s : RAMMachine) (off : Nat) (m : Bytes) : Prop
    extends Ledger a s off m where
  flags : HasWord s 21 (flagsWord a)

def inFlightTrace (p : Buffers) : List Event :=
  [event p 62,event p 66,event p 70]

theorem inFlight_run (e : Loaded l a) {m : Bytes} (h : Ledger a s 62 m) :
    ∃ t, Steps (buffers a).entry (inFlightTrace (buffers a)) s t ∧
      Flagged a t (if inFlight (arena a a.initial) (req a) then 72 else 106) m := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  have pc : At (a := a) l s 62 := ⟨by rw [← base];exact h.pc,h.fixed⟩
  let u := regStep l.actualEntry 62 s 21 (flagsWord a)
  have shift := one_srli (src := 20) (dst := 21) e pc (by decide) (by decide) (by decide)
    (packed a) h.detail 24 rfl
  have cu : At (a := a) l u 66 := shift.2
  have flags : HasWord u 21 (flagsWord a) := word_set (by decide) _
  let v := regStep l.actualEntry 66 u 10 (flagsWord a &&& 4)
  have test := one_andi (src := 21) (dst := 10) e cu (by decide) (by decide) (by decide)
    (flagsWord a) flags 4 rfl
  have cv : At (a := a) l v 70 := test.2
  have branch := one_branch (lhs := 10) (rhs := 0) (target := 106) e cv (by decide)
    .eq 36 (flagsWord a &&& 4) 0 (by decide) (by decide) (word_set (by decide) _) rfl rfl
    (pc_relative _ _ rfl) (by decide)
  have taken : Quic.HeapFree.RISCV64.Condition.eq.holds (flagsWord a &&& 4) 0 =
      (!inFlight (arena a a.initial) (req a)) := by
    have bit : (flagsWord a &&& 4 != 0) = inFlight (arena a a.initial) (req a) :=
      inFlight_shift _ _
    rw [← bit]
    apply Bool.eq_iff_iff.mpr
    simp [Quic.HeapFree.RISCV64.Condition.holds]
  dsimp only at branch
  rw [taken] at branch
  by_cases hit : inFlight (arena a a.initial) (req a) = true
  · simp only [hit, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at branch ⊢
    refine ⟨_,?_,⟨⟨⟨skip_keeps (regStep_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),branch.2.frame,h.saved,h.writes⟩,
      by rw [buffer_entry e];exact branch.2.pc,
      skip_keeps (regStep_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
      skip_keeps (regStep_keeps (regStep_keeps (h.recPtr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
      skip_keeps (regStep_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
      skip_keeps (regStep_keeps (regStep_keeps (h.ack) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
      h.scratch.regStep.regStep.skipStep,
      skip_keeps (regStep_keeps (regStep_keeps (h.detail) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),h.view⟩,
      skip_keeps (regStep_keeps (flags) (by decide) (by decide) (by decide)) (by decide) (by decide)⟩⟩
    unfold inFlightTrace event
    rw [buffer_entry e]
    exact shift.1.append (test.1.append branch.1)
  · simp only [hit, Bool.not_false, ↓reduceIte] at branch ⊢
    refine ⟨_,?_,⟨⟨⟨jump_keeps (regStep_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),branch.2.frame,h.saved,h.writes⟩,
      by rw [buffer_entry e];exact branch.2.pc,
      jump_keeps (regStep_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
      jump_keeps (regStep_keeps (regStep_keeps (h.recPtr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
      jump_keeps (regStep_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
      jump_keeps (regStep_keeps (regStep_keeps (h.ack) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
      h.scratch.regStep.regStep.jumpStep,
      jump_keeps (regStep_keeps (regStep_keeps (h.detail) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),h.view⟩,
      jump_keeps (regStep_keeps (flags) (by decide) (by decide) (by decide)) (by decide) (by decide)⟩⟩
    unfold inFlightTrace event
    rw [buffer_entry e]
    exact shift.1.append (test.1.append branch.1)


def elicitingTrace (p : Buffers) : List Event :=
  [event p 106,event p 110]

theorem eliciting_run (e : Loaded l a) {m : Bytes} (h : Flagged a s 106 m) :
    ∃ t, Steps (buffers a).entry (elicitingTrace (buffers a)) s t ∧
      Ledger a t (if eliciting (arena a a.initial) (req a) then 112 else 152) m := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  have pc : At (a := a) l s 106 := ⟨by rw [← base];exact h.pc,h.fixed⟩
  have flags := h.flags
  let v := regStep l.actualEntry 106 s 10 (flagsWord a &&& 2)
  have test := one_andi (src := 21) (dst := 10) e pc (by decide) (by decide) (by decide)
    (flagsWord a) flags 2 rfl
  have cv : At (a := a) l v 110 := test.2
  have branch := one_branch (lhs := 10) (rhs := 0) (target := 152) e cv (by decide)
    .eq 42 (flagsWord a &&& 2) 0 (by decide) (by decide) (word_set (by decide) _) rfl rfl
    (pc_relative _ _ rfl) (by decide)
  have taken : Quic.HeapFree.RISCV64.Condition.eq.holds (flagsWord a &&& 2) 0 =
      (!eliciting (arena a a.initial) (req a)) := by
    have bit : (flagsWord a &&& 2 != 0) = eliciting (arena a a.initial) (req a) :=
      eliciting_shift _ _
    rw [← bit]
    apply Bool.eq_iff_iff.mpr
    simp [Quic.HeapFree.RISCV64.Condition.holds]
  dsimp only at branch
  rw [taken] at branch
  by_cases hit : eliciting (arena a a.initial) (req a) = true
  · simp only [hit, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at branch ⊢
    refine ⟨_,?_,⟨⟨skip_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide),branch.2.frame,h.saved,h.writes⟩,
      by rw [buffer_entry e];exact branch.2.pc,
      skip_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide),
      skip_keeps (regStep_keeps (h.recPtr) (by decide) (by decide) (by decide)) (by decide) (by decide),
      skip_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide),
      skip_keeps (regStep_keeps (h.ack) (by decide) (by decide) (by decide)) (by decide) (by decide),
      h.scratch.regStep.skipStep,
      skip_keeps (regStep_keeps (h.detail) (by decide) (by decide) (by decide)) (by decide) (by decide),h.view⟩⟩
    unfold elicitingTrace event
    rw [buffer_entry e]
    exact test.1.append branch.1
  · simp only [hit, Bool.not_false, ↓reduceIte] at branch ⊢
    refine ⟨_,?_,⟨⟨jump_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide),branch.2.frame,h.saved,h.writes⟩,
      by rw [buffer_entry e];exact branch.2.pc,
      jump_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide),
      jump_keeps (regStep_keeps (h.recPtr) (by decide) (by decide) (by decide)) (by decide) (by decide),
      jump_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide),
      jump_keeps (regStep_keeps (h.ack) (by decide) (by decide) (by decide)) (by decide) (by decide),
      h.scratch.regStep.jumpStep,
      jump_keeps (regStep_keeps (h.detail) (by decide) (by decide) (by decide)) (by decide) (by decide),h.view⟩⟩
    unfold elicitingTrace event
    rw [buffer_entry e]
    exact test.1.append branch.1

end Quic.RecordGone.RISCV64