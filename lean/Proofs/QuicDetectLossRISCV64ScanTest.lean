import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64Scanning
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
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

def scanTestTrace (p : Buffers) (c : Address) :=
  [event p 196,event p 200 [(.read,c+2216,8)],event p 204]

theorem scanTest_run (e : Loaded l a) (valid : a.input.x.space ≤ 2)
    {i : Nat} (h : Scanning a s i 196) :
    ∃ t, Steps (buffers a).entry (scanTestTrace (buffers a) (connection a)) s t ∧
      Scanning a t i (if a.input.x.occupied.length ≤ i then 448 else 208) := by
  let p := buffers a
  have f : Field p (connection a+2216) (a.input.c+2216) :=
    a.input.connField 2216 (by decide) (by decide)
  have same : View (buffers a) (arena a s) (arena a s) := fun _ _ => rfl
  have fits := a.input.indexFits valid h.bound
  have pc : At (a := a) l s 196 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  have ad := one_addi (src := 9) (dst := 31) e pc (by decide) (by decide) (by decide)
    (connection a) h.connPtr 2047 rfl
  let u := regStep l.actualEntry 196 s 31 (connection a+2047)
  have cu : At (a := a) l u 200 := ad.2
  have scope : canRead p (connection a+2216) 8 := ⟨by decide,f.aligned e.geometry,.inl (f.area e.geometry)⟩
  have ptr : HasWord u 31 (connection a+2047) := word_set (by decide) _
  have rd := one_load8 (src := 31) (dst := 5) e cu (by decide) (by decide) (by decide)
    (connection a+2047) ptr 169 rfl (connection a+2216) (by rw [BitVec.add_assoc];rfl) scope
  let count := RangesAdd.readWord (arena a s) (a.input.c+2216)
  have num : count.toNat = a.input.x.occupied.length := h.count valid
  have val : mappedBytes (mapping a u) (connection a+2216) 8 = count :=
    prior_word (s := u) same e f
  dsimp only at rd
  rw [val] at rd
  let v := regStep l.actualEntry 200 u 5 count
  have cv : At (a := a) l v 204 := rd.2
  have br := one_branch (lhs := 22) (rhs := 5) (target := 448) e cv (by decide)
    .ge 244 (BitVec.ofNat 64 i) count (by decide) (by decide)
    (regStep_keeps (regStep_keeps (h.cursor) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (word_set (by decide) _) rfl (pc_relative _ _ rfl) (by decide)
  dsimp only at br
  simp only [ge_test,decide_eq_true_eq,num,fits] at br
  have x : u.regs.get? .x31 = some (connection a+2047) := ptr
  unfold scanTestTrace event
  rw [buffer_entry e]
  by_cases done : a.input.x.occupied.length ≤ i
  · rw [if_pos done,if_pos done] at br
    rw [if_pos done]
    refine ⟨_,?_,⟨⟨jump_keeps (regStep_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),br.2.frame,h.saved,h.writes⟩,by rw [buffer_entry e];exact br.2.pc,h.bound,h.progress,
    jump_keeps (regStep_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (regStep_keeps (h.index) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    h.scratch.regStep.regStep.jumpStep,
    jump_keeps (regStep_keeps (regStep_keeps (h.ptr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (regStep_keeps (h.number) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (regStep_keeps (h.delay) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (regStep_keeps (h.cutoff) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (regStep_keeps (h.latest) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (regStep_keeps (h.cursor) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    h.first,
    h.last,
    h.span,
    h.history,
    h.remaining⟩⟩
    simpa only [observe,reg,x,Option.getD_some,List.cons_append,List.nil_append,
      BitVec.add_assoc,show (2047 : Address)+169 = 2216 by decide] using ad.1.append (rd.1.append br.1)
  · rw [if_neg done,if_neg done] at br
    rw [if_neg done]
    refine ⟨_,?_,⟨⟨skip_keeps (regStep_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),br.2.frame,h.saved,h.writes⟩,by rw [buffer_entry e];exact br.2.pc,h.bound,h.progress,
    skip_keeps (regStep_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    skip_keeps (regStep_keeps (regStep_keeps (h.index) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    skip_keeps (regStep_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    h.scratch.regStep.regStep.skipStep,
    skip_keeps (regStep_keeps (regStep_keeps (h.ptr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    skip_keeps (regStep_keeps (regStep_keeps (h.number) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    skip_keeps (regStep_keeps (regStep_keeps (h.delay) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    skip_keeps (regStep_keeps (regStep_keeps (h.cutoff) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    skip_keeps (regStep_keeps (regStep_keeps (h.latest) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    skip_keeps (regStep_keeps (regStep_keeps (h.cursor) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    h.first,
    h.last,
    h.span,
    h.history,
    h.remaining⟩⟩
    simpa only [observe,reg,x,Option.getD_some,List.cons_append,List.nil_append,
      BitVec.add_assoc,show (2047 : Address)+169 = 2216 by decide] using ad.1.append (rd.1.append br.1)

end Quic.DetectLoss.Machine.RISCV64
