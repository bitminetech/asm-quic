import Proofs.QuicRefAckedRISCV64Miss
import Proofs.QuicRefAckedGeometry

noncomputable section
namespace Quic.RefAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



theorem isReset (v : UInt8) :
    Quic.HeapFree.RISCV64.Condition.holds .eq (v.toBitVec.setWidth 64) 7 =
      decide (v = 7) := by
  cases v with
  | ofBitVec a => cases a; decide +revert +kernel

theorem Selected.taken {b : Address} {off : Nat} {dest : Address} (h : Selected a s)
    (f : CallFrame a (jumpStep b off s dest)) : Selected a (jumpStep b off s dest) :=
  ⟨⟨jump_keeps h.sp (by decide) (by decide),f,h.saved,h.writes⟩,
    jump_keeps h.base (by decide) (by decide),
    jump_keeps h.refPtr (by decide) (by decide),
    h.stack,h.scratch.jumpStep,jump_keeps h.result (by decide) (by decide),h.first⟩

theorem Selected.next {b : Address} {off : Nat} (h : Selected a s)
    (f : CallFrame a (skipStep b off s)) : Selected a (skipStep b off s) :=
  ⟨⟨skip_keeps h.sp (by decide) (by decide),f,h.saved,h.writes⟩,
    skip_keeps h.base (by decide) (by decide),
    skip_keeps h.refPtr (by decide) (by decide),
    h.stack,h.scratch.skipStep,skip_keeps h.result (by decide) (by decide),h.first⟩


def liveTrace (p : Buffers) (ref : Address) : List Event :=
  [event p 54 [(.read,ref,1)],event p 58,event p 60]

theorem live_run (e : Loaded l a) (h : Selected a s)
    (pc : AtSite a s 54) :
    ∃ t, Steps (buffers a).entry (liveTrace (buffers a) (frameRef a)) s t ∧ Selected a t ∧
      AtSite a t (if tag a = 7 then 96 else 64) := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  have at54 : At (a := a) l s 54 := ⟨by rw [← base]; exact pc,h.fixed⟩
  have grant : canRead p (frameRef a) 1 :=
    ⟨Or.inl rfl,Nat.mod_one _,Or.inl (by simpa using ref_scope e 0 1 (by decide) (by decide))⟩
  have rd := one_load_u1 (src := 8) (dst := 5) e at54 (by decide) (by decide) (by decide)
    (frameRef a) h.refPtr 0 rfl (frameRef a) (by change frameRef a + 0 = _; simp) grant
  have value : mappedBytes (mapping a s) (frameRef a) 1 = (tag a).toBitVec := by
    rw [← tag_byte e h.stack]
    simp [mappedBytes,mapping,bytes,mappedBytesView,BitVec.ofNat_toNat]
    rw [if_pos (frameRef a).isLt]
  dsimp only at rd
  rw [value] at rd
  have x8 : s.regs.get? .x8 = some (frameRef a) := h.refPtr
  have obs : observe (address l.actualEntry 54) 54 s = event p 54 [(.read,frameRef a,1)] := by
    unfold event
    rw [base]
    simp [observe,reg,x8]
  rw [obs] at rd
  let u := regStep l.actualEntry 54 s 5 ((tag a).toBitVec.setWidth 64)
  have cu : At (a := a) l u 58 := rd.2
  let v := regStep l.actualEntry 58 u 6 7
  have c := one_addi (src := 0) (dst := 6) e cu (by decide) (by decide) (by decide) 0 rfl 7 rfl
  have cv : At (a := a) l v 60 := c.2
  have value : HasWord u 5 ((tag a).toBitVec.setWidth 64) := word_set (by decide) _
  have test : HasWord v 5 ((tag a).toBitVec.setWidth 64) :=
    regStep_keeps value (by decide) (by decide) (by decide)
  have sv : Selected a v := by
    have su : Selected a u :=
      ⟨⟨regStep_keeps h.sp (by decide) (by decide) (by decide),cu.frame,h.saved,h.writes⟩,
       regStep_keeps h.base (by decide) (by decide) (by decide),
       regStep_keeps h.refPtr (by decide) (by decide) (by decide),h.stack,h.scratch.regStep,
       regStep_keeps h.result (by decide) (by decide) (by decide),h.first⟩
    exact ⟨⟨regStep_keeps su.sp (by decide) (by decide) (by decide),cv.frame,su.saved,su.writes⟩,
       regStep_keeps su.base (by decide) (by decide) (by decide),
       regStep_keeps su.refPtr (by decide) (by decide) (by decide),su.stack,su.scratch.regStep,
       regStep_keeps su.result (by decide) (by decide) (by decide),su.first⟩
  have b := one_branch (lhs := 5) (rhs := 6) (target := 96) e cv (by decide)
    .eq 36 _ 7 (by decide) (by decide) test (word_set (by decide) _) rfl
    (pc_relative _ _ rfl) (by decide)
  dsimp only at b
  rw [isReset] at b
  by_cases seven : tag a = 7
  · simp only [decide_eq_true_eq,if_pos seven] at b
    have path := rd.1.append (c.1.append b.1)
    unfold event at path
    rw [base] at path
    refine ⟨_,?_,sv.taken b.2.frame,?_⟩
    · unfold liveTrace event
      rw [buffer_entry e]
      exact path
    · unfold AtSite
      rw [if_pos seven,buffer_entry e]
      exact b.2.pc
  · simp only [decide_eq_true_eq,if_neg seven] at b
    have path := rd.1.append (c.1.append b.1)
    unfold event at path
    rw [base] at path
    refine ⟨_,?_,sv.next b.2.frame,?_⟩
    · unfold liveTrace event
      rw [buffer_entry e]
      exact path
    · unfold AtSite
      rw [if_neg seven,buffer_entry e]
      exact b.2.pc

end Quic.RefAcked.RISCV64
