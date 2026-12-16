import Proofs.QuicDetectLossX86Scale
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
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)

open Quic.HeapFree.X86_64 (cmp)

def floorTrace (p : Buffers) (x : Expected.Input) : List Event :=
  [⟨addr p.entry 144,7,[]⟩,⟨addr p.entry 151,2,[]⟩] ++
    if (1000 : Address).toNat < (scaledW x).toNat then [] else [⟨addr p.entry 153,6,[]⟩]

theorem floor_run (e : Loaded l a) (targets : Targets (buffers a))
    (ok : ¬ (scaledW a.input.x).toNat < (maxW a.input.x).toNat) (h : Scaled a s 144) :
    ∃ t, Steps (buffers a).entry (floorTrace (buffers a) a.input.x) s t ∧ DelayReady a t 159 := by
  let p := buffers a
  have image := h.toControl.image e
  have code := canonical_code e
  let u := scalar p.entry s 144
  let v := scalar p.entry u 151
  have path : Steps p.entry [⟨addr p.entry 144,7,[]⟩,⟨addr p.entry 151,2,[]⟩] s v :=
    scalarStep (s := s) 144 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 144 ≠ 708) h))
      (scalarStep (s := u) 151 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 151 ≠ 708) h)) (.stop v))
  have pc : v.rip = addr p.entry (if (1000 : Address).toNat < (scaledW a.input.x).toNat then 159 else 153) := by
    change addr p.entry (if (!(cmp s .q s.regs.r13 1000).flags.cf &&
      !(cmp s .q s.regs.r13 1000).flags.zf) then 159 else 153) = _
    simp only [above,h.amount]
  unfold floorTrace
  by_cases hi : (1000 : Address).toNat < (scaledW a.input.x).toNat
  · rw [if_pos hi] at pc ⊢
    refine ⟨v,path,⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,pc,h.base,h.index,h.connPtr,h.ptr,h.view,h.number⟩,?_⟩
    rw [delay_split_word,if_neg ok,wordMaximum,if_pos hi];exact h.amount
  · rw [if_neg hi] at pc ⊢
    let t := scalar p.entry v 153
    have last :=
      scalarStep (s := v) 153 (by decide) image pc h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 153 ≠ 708) h)) (.stop t)
    refine ⟨t,path.append last,⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,rfl,h.base,h.index,h.connPtr,h.ptr,h.view,h.number⟩,?_⟩
    rw [delay_split_word,if_neg ok,wordMaximum,if_neg hi];rfl

end Quic.DetectLoss.Machine.X86_64
