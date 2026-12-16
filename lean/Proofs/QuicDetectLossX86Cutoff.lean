import Proofs.QuicDetectLossX86Granularity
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
set_option maxHeartbeats 900000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)

open Quic.HeapFree.X86_64 (cmp comparison_carry)

def cutoffTrace (p : Buffers) (x : Expected.Input) : List Event :=
  [⟨addr p.entry 159,7,[(.read,p.state+208,8)]⟩,⟨addr p.entry 166,3,[]⟩,⟨addr p.entry 169,2,[]⟩] ++
    if (delayW x).toNat ≤ (clockW x).toNat then [] else [⟨addr p.entry 171,7,[]⟩]

theorem cutoff_run (e : Loaded l a) (targets : Targets (buffers a))
    (valid : a.input.x.space ≤ 2) (h : DelayReady a s 159) :
    ∃ t, Steps (buffers a).entry (cutoffTrace (buffers a) a.input.x) s t ∧ WithCutoff a t := by
  let p := buffers a
  have image := h.toControl.image e
  have code := canonical_code e
  let u : Cpu := {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.r15+208)},rip := addr p.entry 166}
  let v : Cpu := {cmp u .q u.regs.rax u.regs.r13 with regs := {u.regs with rax := u.regs.rax-u.regs.r13}, rip := addr p.entry 169}
  let w : Cpu := {v with rip := addr p.entry (if !v.flags.cf then 178 else 171)}
  have num : u.regs.rax = clockW a.input.x := by
    change s.mem.readSize .q (s.regs.r15+208) = _
    rw [h.base]
    exact (prior_word h.view e a.input.nowField).trans (a.input.clock valid)
  have path :=
    scalarStep (s := s) 159 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 159 ≠ 708) h))
      (scalarStep (s := u) 166 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 166 ≠ 708) h))
        (scalarStep (s := v) 169 (by decide) image rfl h.running code
          targets.space targets.record targets.retire targets.congestion targets.persistent
          (fun h => False.elim ((by decide : 169 ≠ 708) h)) (.stop w)))
  have run : Steps p.entry [⟨addr p.entry 159,7,[(.read,p.state+208,8)]⟩,
      ⟨addr p.entry 166,3,[]⟩,⟨addr p.entry 169,2,[]⟩] s w := by
    simpa only [observe,h.base] using path
  have delay : u.regs.r13 = delayW a.input.x := h.delay
  have pc : w.rip = addr p.entry (if (delayW a.input.x).toNat ≤ (clockW a.input.x).toNat then 178 else 171) := by
    change addr p.entry (if !(cmp u .q u.regs.rax u.regs.r13).flags.cf then 178 else 171) = _
    simp only [comparison_carry,num,delay,Bool.not_eq_true',decide_eq_false_iff_not,Nat.not_lt]
  unfold cutoffTrace
  by_cases enough : (delayW a.input.x).toNat ≤ (clockW a.input.x).toNat
  · rw [if_pos enough] at pc ⊢
    refine ⟨w,run,⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,pc,h.base,h.index,h.connPtr,h.ptr,h.view,h.number⟩,h.delay,?_⟩
    change u.regs.rax-u.regs.r13 = _
    rw [num,delay,cutoffW,wordCutoff,if_pos enough]
  · rw [if_neg enough] at pc ⊢
    let t := scalar p.entry w 171
    have last :=
      scalarStep (s := w) 171 (by decide) image pc h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 171 ≠ 708) h)) (.stop t)
    refine ⟨t,run.append last,⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,rfl,h.base,h.index,h.connPtr,h.ptr,h.view,h.number⟩,h.delay,?_⟩
    rw [cutoffW,wordCutoff,if_neg enough];rfl

end Quic.DetectLoss.Machine.X86_64
