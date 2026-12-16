import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86CCStage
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

structure CCStart (a : Invocation os) (s : Cpu) : Prop extends Launched a .congestion s where
  progress : Progress (buffers a).extent a.input.c a.input.x (arena a a.initial) a.input.x.occupied.length (arena a s)
  connPtr : s.regs.rbx = (connection a)
  span : s.mem.readSize .q (slot (buffers a) 96) = (spanWord a.input.x)
  conn : s.regs.rdi = connection a
  arg : s.regs.rsi = slot (buffers a) 24
  now : s.regs.rdx = (buffers a).state+208
  word : s.mem.readSize .q (slot (buffers a) 24) = lossWord a.input.x

def ccLaunchTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 644,3,[]⟩,⟨addr p.entry 647,5,[]⟩,⟨addr p.entry 652,7,[]⟩]

theorem ccLaunch_run (e : Loaded l a) (targets : Targets (buffers a))
    (h : CCFrame a s 644) (idx : s.mem.readSize .q (slot (buffers a) 24) = lossWord a.input.x) :
    ∃ t, Steps (buffers a).entry (ccLaunchTrace (buffers a) ++ [callEvent (buffers a) .congestion]) s t ∧
      CCStart a t := by
  let p := buffers a
  let u : Cpu := {s with regs := {s.regs with rdi := s.regs.rbx},rip := addr p.entry 647}
  let v : Cpu := {u with regs := {u.regs with rsi := u.regs.rsp+24},rip := addr p.entry 652}
  let t : Cpu := {v with regs := {v.regs with rdx := v.regs.r15+208},rip := addr p.entry 659}
  have image := h.toControl.image e
  have code := canonical_code e
  have path : Steps p.entry (ccLaunchTrace p) s t :=
    scalarStep (s := s) 644 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 644 ≠ 708) h))
      (scalarStep (s := u) 647 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 647 ≠ 708) h))
        (scalarStep (s := v) 652 (by decide) image rfl h.running code
          targets.space targets.record targets.retire targets.congestion targets.persistent
          (fun h => False.elim ((by decide : 652 ≠ 708) h)) (.stop t)))
  have ct : Control a t := ⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩
  obtain ⟨call,entered,view⟩ := launch_site e targets ct .congestion rfl
  have keep (i : Nat) (fit : i+8 ≤ 176) :
      (launch p .congestion t).mem.readSize .q (slot p i) = s.mem.readSize .q (slot p i) :=
    pushed_keep p s.mem (linkPC p .congestion) fit
  refine ⟨_,path.append call,entered,h.progress.reframe view,h.connPtr,(keep 96 (by decide)).trans h.span,
    h.connPtr,?_,?_,(keep 24 (by decide)).trans idx⟩
  · change s.regs.rsp+24 = _
    rw [h.sp];rfl
  · change s.regs.r15+208 = _
    rw [h.base]

def ccSetup (p : Buffers) := ccStageTrace p ++ ccLaunchTrace p ++ [callEvent p .congestion]

theorem cc_start (e : Loaded l a) (targets : Targets (buffers a)) (h : CCFrame a s 644) :
    ∃ t, Steps (buffers a).entry (ccSetup (buffers a)) s t ∧ CCStart a t := by
  obtain ⟨u,store,hu,idx⟩ := cc_stage e h
  obtain ⟨t,call,ht⟩ := ccLaunch_run e targets hu idx
  exact ⟨t,by simpa only [ccSetup,List.append_assoc] using store.append call,ht⟩

end Quic.DetectLoss.Machine.X86_64
