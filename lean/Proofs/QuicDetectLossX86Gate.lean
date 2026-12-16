import Proofs.QuicHeapFreeX86Words
import Proofs.QuicDetectLossX86Locate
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


structure Selected (a : Invocation os) (s : Cpu) (off : Nat) : Prop extends Control a s where
  pc : s.rip = addr (buffers a).entry off
  base : s.regs.r15 = (buffers a).state
  index : s.regs.rbp = (space a)
  connPtr : s.regs.rbx = (connection a)
  view : View (buffers a) (arena a s) (arena a a.initial)

open Quic.HeapFree.X86_64 (cmp comparison_carry comparison_zero)

def gateTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 27,4,[]⟩,⟨addr p.entry 31,6,[]⟩]

theorem gate (e : Loaded l a) (targets : Targets (buffers a)) (h : Located a s) :
    ∃ t, Steps (buffers a).entry (gateTrace (buffers a)) s t ∧
      Selected a t (if 2 < a.input.x.space then 689 else 37) := by
  let p := buffers a
  let u := scalar p.entry s 27
  let t := scalar p.entry u 31
  have image := h.toControl.image e
  have code := canonical_code e
  have path : Steps p.entry (gateTrace p) s t :=
    scalarStep (s := s) 27 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent (by intro hx;contradiction)
      (scalarStep (s := u) 31 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (by intro hx;contradiction) (.stop t))
  have guard : (!u.flags.cf && !u.flags.zf) = true ↔ 2 < a.input.x.space := by
    change (!(cmp s .q s.regs.rbp 2).flags.cf && !(cmp s .q s.regs.rbp 2).flags.zf) = true ↔ _
    rw [comparison_carry,comparison_zero,h.index]
    have eq : (space a).toNat = a.input.x.space := a.input.space_nat
    simp only [Bool.and_eq_true_iff,Bool.not_eq_true',decide_eq_false_iff_not]
    have two : (2 : Address).toNat = 2 := rfl
    have same : space a = 2 ↔ (space a).toNat = (2 : Address).toNat := ⟨fun h => by rw [h],BitVec.eq_of_toNat_eq⟩
    rw [same,two]
    omega
  refine ⟨t,path,⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,?_,h.base,h.index,h.connPtr,h.view⟩
  change addr p.entry (if (!u.flags.cf && !u.flags.zf) then 689 else 37) = _
  simp only [guard,p]

end Quic.DetectLoss.Machine.X86_64
