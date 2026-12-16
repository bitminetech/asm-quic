import Proofs.QuicRefAckedRISCV64Compare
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



theorem Gate.constant {b : Address} {off : Nat} {val : Address} (h : Gate a s)
    (f : CallFrame a (regStep b off s 6 val)) : Gate a (regStep b off s 6 val) :=
  ⟨⟨regStep_keeps h.sp (by decide) (by decide) (by decide),f,h.saved,h.writes⟩,
    regStep_keeps h.state (by decide) (by decide) (by decide),
    regStep_keeps h.arg (by decide) (by decide) (by decide),
    regStep_keeps h.base (by decide) (by decide) (by decide),
    regStep_keeps h.refPtr (by decide) (by decide) (by decide),
    h.scratch.regStep,h.stack⟩

theorem Gate.taken {b : Address} {off : Nat} {dest : Address} (h : Gate a s)
    (f : CallFrame a (jumpStep b off s dest)) : Gate a (jumpStep b off s dest) :=
  ⟨⟨jump_keeps h.sp (by decide) (by decide),f,h.saved,h.writes⟩,
    jump_keeps h.state (by decide) (by decide),
    jump_keeps h.arg (by decide) (by decide),
    jump_keeps h.base (by decide) (by decide),
    jump_keeps h.refPtr (by decide) (by decide),
    h.scratch.jumpStep,h.stack⟩

theorem Gate.next {b : Address} {off : Nat} (h : Gate a s)
    (f : CallFrame a (skipStep b off s)) : Gate a (skipStep b off s) :=
  ⟨⟨skip_keeps h.sp (by decide) (by decide),f,h.saved,h.writes⟩,
    skip_keeps h.state (by decide) (by decide),
    skip_keeps h.arg (by decide) (by decide),
    skip_keeps h.base (by decide) (by decide),
    skip_keeps h.refPtr (by decide) (by decide),
    h.scratch.skipStep,h.stack⟩

def routeTrace (p : Buffers) (k : UInt8) : List Event :=
  [event p 32,event p 34] ++
    if k = 2 then [] else [event p 38,event p 40]

theorem route_run (e : Loaded l a) (h : Tagged a s) :
    ∃ t, Steps (buffers a).entry (routeTrace (buffers a) (tag a)) s t ∧
      Gate a t ∧ t.regs.get? .PC = some (address (buffers a).entry (if tag a = 2 ∨ tag a = 7 then 44 else 106)) := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  have pc : At (a := a) l s 32 := ⟨by rw [← base]; exact h.pc,h.fixed⟩
  let u := regStep l.actualEntry 32 s 6 2
  have c := one_addi (src := 0) (dst := 6) e pc (by decide) (by decide) (by decide) 0 rfl 2 rfl
  have cu : At (a := a) l u 34 := c.2
  have gu : Gate a u := h.toGate.constant cu.frame
  have vu : HasWord u 5 ((tag a).toBitVec.setWidth 64) :=
    regStep_keeps h.value (by decide) (by decide) (by decide)
  have first := one_branch (lhs := 5) (rhs := 6) (target := 44) e cu (by decide)
    .eq 10 _ 2 (by decide) (by decide) vu (word_set (by decide) _) rfl
    (pc_relative _ _ rfl) (by decide)
  dsimp only at first
  rw [compare2] at first
  by_cases two : tag a = 2
  · simp only [decide_eq_true_eq,if_pos two] at first
    let t := jumpStep l.actualEntry 34 u (address l.actualEntry 44)
    have gt : Gate a t := gu.taken first.2.frame
    refine ⟨t,?_,gt,?_⟩
    · rw [routeTrace,if_pos two,List.append_nil]
      unfold event
      rw [buffer_entry e]
      exact c.1.append first.1
    · rw [if_pos (Or.inl two),buffer_entry e]
      exact first.2.pc
  simp only [decide_eq_true_eq,if_neg two] at first
  let v := skipStep l.actualEntry 34 u
  have gv : Gate a v := gu.next first.2.frame
  have cv : At (a := a) l v 38 := first.2
  let w := regStep l.actualEntry 38 v 6 7
  have d := one_addi (src := 0) (dst := 6) e cv (by decide) (by decide) (by decide) 0 rfl 7 rfl
  have cw : At (a := a) l w 40 := d.2
  have gw : Gate a w := gv.constant cw.frame
  have vv : HasWord v 5 ((tag a).toBitVec.setWidth 64) := skip_keeps vu (by decide) (by decide)
  have vw : HasWord w 5 ((tag a).toBitVec.setWidth 64) :=
    regStep_keeps vv (by decide) (by decide) (by decide)
  have last := one_branch (lhs := 5) (rhs := 6) (target := 106) e cw (by decide)
    .ne 66 _ 7 (by decide) (by decide) vw (word_set (by decide) _) rfl
    (pc_relative _ _ rfl) (by decide)
  dsimp only at last
  rw [compare7] at last
  by_cases seven : tag a = 7
  · simp only [decide_eq_true_eq,if_neg (show ¬ tag a ≠ 7 from fun n => n seven)] at last
    let t := skipStep l.actualEntry 40 w
    have gt : Gate a t := gw.next last.2.frame
    refine ⟨t,?_,gt,?_⟩
    · rw [routeTrace,if_neg two]
      unfold event
      rw [buffer_entry e]
      exact c.1.append (first.1.append (d.1.append last.1))
    · rw [if_pos (Or.inr seven),buffer_entry e]
      exact last.2.pc
  simp only [decide_eq_true_eq,if_pos seven] at last
  let t := jumpStep l.actualEntry 40 w (address l.actualEntry 106)
  have gt : Gate a t := gw.taken last.2.frame
  refine ⟨t,?_,gt,?_⟩
  · rw [routeTrace,if_neg two]
    unfold event
    rw [buffer_entry e]
    exact c.1.append (first.1.append (d.1.append last.1))
  · rw [if_neg (show ¬ (tag a = 2 ∨ tag a = 7) from fun h => h.elim two seven),buffer_entry e]
    exact last.2.pc

end Quic.RefAcked.RISCV64
