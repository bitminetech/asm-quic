import Proofs.QuicRefLostRISCV64Resolve
import Proofs.QuicRefLostGeometry

noncomputable section
namespace Quic.RefLost.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}




def discardTrace (p : Buffers) (v : Address) : List Event :=
  [event p 66 [(.read,v,8)],event p 70,event p 74]

theorem discard_run (e : Loaded l a) (h : Crypto a s)
    (pc : AtSite a s 66) :
    ∃ t, Steps (buffers a).entry (discardTrace (buffers a) (spacePtr a)) s t ∧ Crypto a t ∧
      AtSite a t (if discarded a then 246 else 78) := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  have c : At (a := a) l s 66 := ⟨by rw [← base];exact pc,h.fixed⟩
  have f := flags_field a
  have rd := one_load8 (src := 10) (dst := 5) e c (by decide) (by decide) (by decide)
    (spacePtr a) h.ptr 0 rfl (spacePtr a) (BitVec.add_zero _)
    ⟨by decide,f.aligned e.geometry,.inl (f.area e.geometry)⟩
  dsimp only at rd
  rw [h.flags e] at rd
  let u := regStep l.actualEntry 66 s 5 (flagsWord a)
  have cu : At (a := a) l u 70 := rd.2
  have test := one_andi (src := 5) (dst := 5) e cu (by decide) (by decide) (by decide)
    (flagsWord a) (word_set (by decide) _) 4 rfl
  let v := regStep l.actualEntry 70 u 5 (flagsWord a &&& 4)
  have cv : At (a := a) l v 74 := test.2
  have branch := one_branch (lhs := 5) (rhs := 0) (target := 246) e cv (by decide)
    .ne 172 (flagsWord a &&& 4) 0 (by decide) (by decide) (word_set (by decide) _) rfl rfl
    (pc_relative _ _ rfl) (by decide)
  have taken : Quic.HeapFree.RISCV64.Condition.ne.holds (flagsWord a &&& 4) 0 = discarded a := by
    rw [masked_discard]
    unfold discarded
    cases (flagsWord a).getLsbD 2 <;> decide
  dsimp only at branch
  rw [taken] at branch
  have sp : HasWord v 2 (frame p) := regStep_keeps (regStep_keeps h.sp (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide)
  have ptr : HasWord v 10 (spacePtr a) := regStep_keeps (regStep_keeps h.ptr (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide)
  have rf : HasWord v 8 (frameRef a) := regStep_keeps (regStep_keeps h.refPtr (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide)
  have x10 : s.regs.get? .x10 = some (spacePtr a) := h.ptr
  by_cases take : discarded a = true
  · rw [if_pos take,if_pos take] at branch
    refine ⟨_,?_,⟨⟨jump_keeps sp (by decide) (by decide),branch.2.frame,h.saved,h.writes⟩,
      jump_keeps rf (by decide) (by decide),h.stack,h.scratch.regStep.regStep.jumpStep,jump_keeps ptr (by decide) (by decide)⟩,?_⟩
    · have path := rd.1.append (test.1.append branch.1)
      unfold discardTrace event
      rw [buffer_entry e]
      simpa only [observe,reg,x10,Option.getD_some,List.cons_append,List.nil_append] using path
    · unfold AtSite;rw [if_pos take,buffer_entry e];exact branch.2.pc
  · rw [if_neg take,if_neg take] at branch
    refine ⟨_,?_,⟨⟨skip_keeps sp (by decide) (by decide),branch.2.frame,h.saved,h.writes⟩,
      skip_keeps rf (by decide) (by decide),h.stack,h.scratch.regStep.regStep.skipStep,skip_keeps ptr (by decide) (by decide)⟩,?_⟩
    · have path := rd.1.append (test.1.append branch.1)
      unfold discardTrace event
      rw [buffer_entry e]
      simpa only [observe,reg,x10,Option.getD_some,List.cons_append,List.nil_append] using path
    · unfold AtSite;rw [if_neg take,buffer_entry e];exact branch.2.pc

end Quic.RefLost.RISCV64
