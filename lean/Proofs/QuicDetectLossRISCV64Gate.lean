import Proofs.QuicDetectLossRISCV64Locate
import Proofs.QuicDetectLossGeometry

noncomputable section
namespace Quic.DetectLoss.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


structure Selected (a : Invocation) (s : RAMMachine) (off : Nat) : Prop extends Control a s where
  pc : s.regs.get? .PC = some (address (buffers a).entry off)
  base : HasWord s 25 ((buffers a).state)
  index : HasWord s 18 (space a)
  connPtr : HasWord s 9 (connection a)
  scratch : Scratch s
  view : View (buffers a) (arena a s) (arena a a.initial)

open Quic.HeapFree.RISCV64

theorem bltu_effect (s : RAMMachine) (pc target lhs rhs : Address) (imm : BitVec 13)
    (rs1 rs2 : regidx)
    (atPC : s.regs.get? .PC = some pc)
    (left : (rX_bits rs1).run s = .ok lhs s) (right : (rX_bits rs2).run s = .ok rhs s)
    (dest : pc + sign_extend (m := 64) imm = target)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE imm rs2 rs1 .BLTU).run s = .ok (.Retire_Success ())
      (if decide (lhs.toNat < rhs.toNat) then put s .nextPC target else s) := by
  have jump := permit_jump s target aligned compressed
  have cmd : zopz0zI_u lhs rhs = decide (lhs.toNat < rhs.toNat) := by
    simp only [zopz0zI_u, Sail.BitVec.toNatInt]
    change decide ((lhs.toNat : Int) < (rhs.toNat : Int)) = _
    simp
  by_cases h : lhs.toNat < rhs.toNat <;>
    simp [execute_BTYPE,run_bind,left,right,cmd,h,run_pure,run_read s .PC pc atPC,
      dest,jump,RETIRE_SUCCESS]

theorem one_bltu {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off target lhs rhs : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (imm : BitVec 13) (x y : Address)
    (lknown : ReadableReg lhs) (rknown : ReadableReg rhs) (lword : HasWord s lhs x) (rword : HasWord s rhs y)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .BTYPE (imm, r (BitVec.ofNat 5 rhs), r (BitVec.ofNat 5 lhs), .BLTU))
    (dest : address load.actualEntry off + sign_extend (m := 64) imm = address load.actualEntry target)
    (even : target % 2 = 0) :
    let t := if decide (x.toNat < y.toNat) then jumpStep load.actualEntry off s (address load.actualEntry target)
      else skipStep load.actualEntry off s
    let next := if decide (x.toNat < y.toNat) then target else off + instructionWidth off
    Steps load.actualEntry [observe (address load.actualEntry off) off s] s t ∧ At (a := a) load t next := by
  let st := stage load.actualEntry off s
  have f := CallFrame.trans h.frame (stage_frame a load.actualEntry off s)
  have compressed := (entry.live st f).2.1
  have pc : st.regs.get? .PC = some (address load.actualEntry off) :=
    (read_put_other _ _ _ _ (by decide)).trans h.pc
  have effect := bltu_effect st _ _ _ _ imm _ _ pc
    (stage_reads _ _ lhs _ lknown lword) (stage_reads _ _ rhs _ rknown rword)
    dest (address_aligned entry target even) compressed
  by_cases taken : decide (x.toNat < y.toNat)
  · simp only [taken, if_true] at effect ⊢
    obtain ⟨ran, pc, fr⟩ := one_jump entry h site _ (by unfold executeLeaf execute; rw [encoding]; exact effect)
    exact ⟨ran, ⟨pc, fr⟩⟩
  · simp only [taken, if_false] at effect ⊢
    exact one_skip entry h site (by unfold executeLeaf execute; rw [encoding]; exact effect)

def gateTrace (p : Buffers) : List Event := [event p 38,event p 40]

theorem gate (e : Loaded l a) (h : Located a s) :
    ∃ t, Steps (buffers a).entry (gateTrace (buffers a)) s t ∧
      Selected a t (if 2 < a.input.x.space then 484 else 44) := by
  let p := buffers a
  have pc : At (a := a) l s 38 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  have li := one_addi (src := 0) (dst := 5) e pc (by decide) (by decide) (by decide) 0 rfl 2 rfl
  let u := regStep l.actualEntry 38 s 5 2
  have at40 : At (a := a) l u 40 := li.2
  have idx : HasWord u 18 (space a) := regStep_keeps h.index (by decide) (by decide) (by decide)
  have br := one_bltu (lhs := 5) (rhs := 18) (target := 484) e at40 (by decide)
    444 2 (space a) (by decide) (by decide) (word_set (by decide) _) idx rfl
    (pc_relative _ _ rfl) (by decide)
  have eq : (space a).toNat = a.input.x.space := a.input.space_nat
  have low : (2 : Address).toNat = 2 := rfl
  dsimp only at br
  simp only [eq,low,decide_eq_true_eq] at br
  have sp : HasWord u 2 (frame p) := regStep_keeps h.sp (by decide) (by decide) (by decide)
  have base : HasWord u 25 p.state := regStep_keeps h.base (by decide) (by decide) (by decide)
  have ptr : HasWord u 9 (connection a) := regStep_keeps h.connPtr (by decide) (by decide) (by decide)
  by_cases bad : 2 < a.input.x.space
  · rw [if_pos bad,if_pos bad] at br
    rw [if_pos bad]
    refine ⟨_,?_,⟨jump_keeps sp (by decide) (by decide),br.2.frame,h.saved,h.writes⟩,
      by rw [buffer_entry e];exact br.2.pc,jump_keeps base (by decide) (by decide),
      jump_keeps idx (by decide) (by decide),jump_keeps ptr (by decide) (by decide),
      h.scratch.regStep.jumpStep,h.view⟩
    unfold gateTrace event
    rw [buffer_entry e]
    exact li.1.append br.1
  · rw [if_neg bad,if_neg bad] at br
    rw [if_neg bad]
    refine ⟨_,?_,⟨skip_keeps sp (by decide) (by decide),br.2.frame,h.saved,h.writes⟩,
      by rw [buffer_entry e];exact br.2.pc,skip_keeps base (by decide) (by decide),
      skip_keeps idx (by decide) (by decide),skip_keeps ptr (by decide) (by decide),
      h.scratch.regStep.skipStep,h.view⟩
    unfold gateTrace event
    rw [buffer_entry e]
    exact li.1.append br.1

end Quic.DetectLoss.Machine.RISCV64
