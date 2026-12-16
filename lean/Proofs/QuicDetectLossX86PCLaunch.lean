import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostX86_64Baseline
import Expected.QuicDetectLossX86CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86PCGate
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
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {d : Children l} {off : Nat}

structure PCStart (a : Invocation os) (s : Cpu) : Prop extends Launched a .persistent s where
  reduced : Reduced a.input (arena a s)
  span : s.mem.readSize .q (slot (buffers a) 96) = (spanWord a.input.x)
  conn : s.regs.rdi = connection a
  arg : s.regs.rsi = slot (buffers a) 96

def pcSetup (p : Buffers) : List Event :=
  [⟨addr p.entry 672,3,[]⟩,⟨addr p.entry 675,5,[]⟩] ++ [callEvent p .persistent]

theorem pc_start (e : Loaded l a) (targets : Targets (buffers a)) (h : PCFrame a s 672) :
    ∃ t, Steps (buffers a).entry (pcSetup (buffers a)) s t ∧ PCStart a t := by
  let p := buffers a
  let u : Cpu := {s with regs := {s.regs with rdi := s.regs.rbx},rip := addr p.entry 675}
  let t : Cpu := {u with regs := {u.regs with rsi := u.regs.rsp+96},rip := addr p.entry 680}
  have image := h.toControl.image e
  have code := canonical_code e
  have path : Steps p.entry [⟨addr p.entry 672,3,[]⟩,⟨addr p.entry 675,5,[]⟩] s t :=
    scalarStep (s := s) 672 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 672 ≠ 708) h))
      (scalarStep (s := u) 675 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 675 ≠ 708) h)) (.stop t))
  have ct : Control a t := ⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩
  obtain ⟨call,entered,view⟩ := launch_site e targets ct .persistent rfl
  have keep : (launch p .persistent t).mem.readSize .q (slot p 96) = s.mem.readSize .q (slot p 96) :=
    pushed_keep p s.mem (linkPC p .persistent) (by decide)
  refine ⟨_,path.append call,entered,h.reduced.reframe view,keep.trans h.span,h.connPtr,?_⟩
  change s.regs.rsp+96 = _
  rw [h.sp];rfl

end Quic.DetectLoss.Machine.X86_64
