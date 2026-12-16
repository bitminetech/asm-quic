import Proofs.QuicDetectLossX86Measure
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)

open Quic.HeapFree.X86_64 (cmp comparison_zero comparison_carry)

theorem above (s : Cpu) (x y : Address) :
    (!(cmp s .q x y).flags.cf && !(cmp s .q x y).flags.zf) = true ↔ y.toNat < x.toNat := by
  rw [comparison_carry,comparison_zero]
  have same : x = y ↔ x.toNat = y.toNat := ⟨fun h => by rw [h],BitVec.eq_of_toNat_eq⟩
  simp only [Bool.and_eq_true_iff,Bool.not_eq_true',decide_eq_false_iff_not,same]
  omega

def maximumTrace (p : Buffers) (x : Expected.Input) : List Event :=
  [⟨addr p.entry 115,3,[]⟩,⟨addr p.entry 118,2,[]⟩] ++
    if (smoothW x).toNat < (latestW x).toNat then [] else [⟨addr p.entry 120,3,[]⟩]

theorem maximum_run (e : Loaded l a) (targets : Targets (buffers a)) (h : Measured a s) :
    ∃ t, Steps (buffers a).entry (maximumTrace (buffers a) a.input.x) s t ∧ Maximum a t := by
  let p := buffers a
  have image := h.toControl.image e
  have code := canonical_code e
  let u := scalar p.entry s 115
  let v := scalar p.entry u 118
  have path : Steps p.entry [⟨addr p.entry 115,3,[]⟩,⟨addr p.entry 118,2,[]⟩] s v :=
    scalarStep (s := s) 115 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 115 ≠ 708) h))
      (scalarStep (s := u) 118 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 118 ≠ 708) h)) (.stop v))
  have pc : v.rip = addr p.entry (if (smoothW a.input.x).toNat < (latestW a.input.x).toNat then 123 else 120) := by
    change addr p.entry (if (!(cmp s .q s.regs.rax s.regs.rcx).flags.cf &&
      !(cmp s .q s.regs.rax s.regs.rcx).flags.zf) then 123 else 120) = _
    simp only [above,h.recent,h.smooth]
  unfold maximumTrace
  by_cases hi : (smoothW a.input.x).toNat < (latestW a.input.x).toNat
  · rw [if_pos hi] at pc ⊢
    exact ⟨v,path,⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,pc,h.base,h.index,h.connPtr,h.ptr,h.view,h.number⟩,by rw [maxW,wordMaximum,if_pos hi];exact h.recent⟩
  · rw [if_neg hi] at pc ⊢
    let t := scalar p.entry v 120
    have last :=
      scalarStep (s := v) 120 (by decide) image pc h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 120 ≠ 708) h)) (.stop t)
    exact ⟨t,path.append last,⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,rfl,h.base,h.index,h.connPtr,h.ptr,h.view,h.number⟩,by rw [maxW,wordMaximum,if_neg hi];exact h.smooth⟩

end Quic.DetectLoss.Machine.X86_64
