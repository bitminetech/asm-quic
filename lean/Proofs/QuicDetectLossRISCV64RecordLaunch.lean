import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64StageIndex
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

def recordLaunchTrace (p : Buffers) := [event p 212,event p 214,event p 216]

theorem recordLaunch_run (e : Loaded l a)
    {i : Nat} (more : i < a.input.x.occupied.length) (h : Scanning a s i 212)
    (idx : getWork (buffers a) (bytes a s) 0 = BitVec.ofNat 64 i) :
    ∃ t, Steps (buffers a).entry (recordLaunchTrace (buffers a) ++ [callEvent (buffers a) .record]) s t ∧
      RecordStart a t i := by
  let p := buffers a
  have pc : At (a := a) l s 212 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  let u := regStep l.actualEntry 212 s 10 (connection a)
  have move := move_reg (src := 9) (dst := 10) e pc (by decide) (by decide) (by decide)
    (connection a) h.connPtr rfl
  have cu : At (a := a) l u 214 := move.2
  let v := regStep l.actualEntry 214 u 11 (frame p + 112)
  have arg := one_addi (src := 2) (dst := 11) e cu (by decide) (by decide) (by decide)
    (frame p) (regStep_keeps h.sp (by decide) (by decide) (by decide)) 112 rfl
  have cv : At (a := a) l v 216 := arg.2
  let t := regStep l.actualEntry 216 v 12 (frame p + 120)
  have out := one_addi (src := 2) (dst := 12) e cv (by decide) (by decide) (by decide)
    (frame p) (regStep_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) 120 rfl
  have ct : Control a t := ⟨regStep_keeps (regStep_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),out.2.frame,h.saved,h.writes⟩
  have pct : AtSite a t (callOffset .record) := by unfold AtSite;rw [buffer_entry e];exact out.2.pc
  obtain ⟨call,entered,_⟩ := launch_site e ct .record pct h.scratch.regStep.regStep.regStep
  have path : Steps p.entry (recordLaunchTrace p) s t := by
    unfold recordLaunchTrace event
    rw [show p.entry = l.actualEntry from buffer_entry e]
    exact move.1.append (arg.1.append out.1)
  have conn : HasWord u 10 (connection a) := word_set (by decide) _
  have inp : HasWord v 11 (frame p+112) := word_set (by decide) _
  have dest : HasWord t 12 (frame p+120) := word_set (by decide) _
  refine ⟨_,path.append call,entered,more,h.progress,
    launch_word p .record (regStep_keeps (regStep_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    launch_word p .record (regStep_keeps (regStep_keeps (regStep_keeps (h.index) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    launch_word p .record (regStep_keeps (regStep_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    launch_word p .record (regStep_keeps (regStep_keeps (regStep_keeps (h.ptr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    launch_word p .record (regStep_keeps (regStep_keeps (regStep_keeps (h.number) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    launch_word p .record (regStep_keeps (regStep_keeps (regStep_keeps (h.delay) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    launch_word p .record (regStep_keeps (regStep_keeps (regStep_keeps (h.cutoff) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    launch_word p .record (regStep_keeps (regStep_keeps (regStep_keeps (h.latest) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    launch_word p .record (regStep_keeps (regStep_keeps (regStep_keeps (h.cursor) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    h.first,
    h.last,
    h.span,
    h.history,
    h.remaining,
    launch_word p .record (regStep_keeps (regStep_keeps (conn) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    launch_word p .record (regStep_keeps (inp) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    launch_word p .record dest (by decide) (by decide) (by decide),idx⟩

end Quic.DetectLoss.Machine.RISCV64
