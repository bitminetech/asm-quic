import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64CCStage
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


variable {d : Children l} {off : Nat}

structure CCStart (a : Invocation) (s : RAMMachine) : Prop extends Launched a .congestion s where
  progress : Progress (buffers a).extent a.input.c a.input.x (arena a a.initial) a.input.x.occupied.length (arena a s)
  connPtr : HasWord s 9 (connection a)
  span : getLocal (buffers a) (bytes a s) 48 = (spanWord a.input.x)
  conn : HasWord s 10 (connection a)
  arg : HasWord s 11 (workWord (buffers a) 0)
  now : HasWord s 12 ((buffers a).state+208)
  word : getWork (buffers a) (bytes a s) 0 = lossWord a.input.x

def ccLaunchTrace (p : Buffers) := [event p 454,event p 456,event p 458]

theorem ccLaunch_run (e : Loaded l a)
    (h : CCFrame a s 454) (idx : getWork (buffers a) (bytes a s) 0 = lossWord a.input.x) :
    ∃ t, Steps (buffers a).entry (ccLaunchTrace (buffers a) ++ [callEvent (buffers a) .congestion]) s t ∧
      CCStart a t := by
  let p := buffers a
  have pc : At (a := a) l s 454 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  let u := regStep l.actualEntry 454 s 10 (connection a)
  have move := move_reg (src := 9) (dst := 10) e pc (by decide) (by decide) (by decide)
    (connection a) h.connPtr rfl
  have cu : At (a := a) l u 456 := move.2
  let v := regStep l.actualEntry 456 u 11 (frame p + 112)
  have arg := one_addi (src := 2) (dst := 11) e cu (by decide) (by decide) (by decide)
    (frame p) (regStep_keeps h.sp (by decide) (by decide) (by decide)) 112 rfl
  have cv : At (a := a) l v 458 := arg.2
  let t := regStep l.actualEntry 458 v 12 (p.state + 208)
  have out := one_addi (src := 25) (dst := 12) e cv (by decide) (by decide) (by decide)
    p.state (regStep_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) 208 rfl
  have ct : Control a t := ⟨regStep_keeps (regStep_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),out.2.frame,h.saved,h.writes⟩
  have pct : AtSite a t (callOffset .congestion) := by unfold AtSite;rw [buffer_entry e];exact out.2.pc
  obtain ⟨call,entered,_⟩ := launch_site e ct .congestion pct h.scratch.regStep.regStep.regStep
  have path : Steps p.entry (ccLaunchTrace p) s t := by
    unfold ccLaunchTrace event
    rw [show p.entry = l.actualEntry from buffer_entry e]
    exact move.1.append (arg.1.append out.1)
  have conn : HasWord u 10 (connection a) := word_set (by decide) _
  have inp : HasWord v 11 (frame p+112) := word_set (by decide) _
  have dest : HasWord t 12 (p.state+208) := word_set (by decide) _
  exact ⟨_,path.append call,entered,h.progress,
    launch_word p .congestion (regStep_keeps (regStep_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),h.span,
    launch_word p .congestion (regStep_keeps (regStep_keeps (conn) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    launch_word p .congestion (regStep_keeps (inp) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    launch_word p .congestion (dest) (by decide) (by decide) (by decide),idx⟩

def ccSetup (p : Buffers) := ccStageTrace p ++ ccLaunchTrace p ++ [callEvent p .congestion]

theorem cc_start (e : Loaded l a) (h : CCFrame a s 452) :
    ∃ t, Steps (buffers a).entry (ccSetup (buffers a)) s t ∧ CCStart a t := by
  obtain ⟨u,store,hu,idx⟩ := cc_stage e h
  obtain ⟨t,call,ht⟩ := ccLaunch_run e hu idx
  exact ⟨t,by simpa only [ccSetup,List.append_assoc] using store.append call,ht⟩

end Quic.DetectLoss.Machine.RISCV64
