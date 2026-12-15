import Proofs.QuicStreamLostARM64Extra
namespace Quic.StreamLoss.ARM64
open Arm64 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : State}

open Quic.CrxTouches.Registered (Obs)

theorem childEqual (os : OS) : Quic.Baseline.Equal (RangesAdd.Registered.requirements (RangesAdd.ARM64.registered os)) := by
  cases os with
  | linux => exact RangesAdd.ARM64.linux_equal
  | windows => exact RangesAdd.ARM64.windows_equal
  | macos => exact RangesAdd.ARM64.macos_equal

theorem keepRun {es : List Obs} (r : ChildResult c.d (RangesAdd.ARM64.registered os) s es t) : Kept s t := by
  obtain ⟨u,trace,run,_,done,_⟩ :=
    RangesAdd.ARM64.registered_execution os c.d.childLoad s r.entered
  have eq := (RangesAdd.Registered.complete_unique
    (step := (RangesAdd.ARM64.registered os).step c.d.childLoad s)
    (done := (RangesAdd.ARM64.registered os).complete c.d.childLoad s)
    RangesAdd.ARM64.transition_deterministic (RangesAdd.ARM64.registered_terminal os _ _)
    (RangesAdd.ARM64.located_runs run) done r.run r.done).2
  subst u
  exact kept run

theorem Launched.returned {es : List Obs} (h : Launched c s)
    (r : ChildResult c.d (RangesAdd.ARM64.registered os) s es t) : Reached c t es := by
  have view : View c c.d.output 12 t :=
    r.restore (childEqual os) h.layout h.args h.ready.view
  have pc : t.pc = (RangesAdd.ARM64.layout c.d.childLoad s).continuation := r.abi.1
  rw [h.layout] at pc
  have keep := keepRun r
  have frame : Frame c t := ⟨view.outside,
    fun x => (keep.memory.perm x).trans (h.ready.frame.2.1 x),
    fun x w ok => keep.memory.readable x w (h.ready.frame.2.2 x w ok)⟩
  have platform : reg t 18 = reg s 18 := r.abi.2.2.2 18 (by decide)
  exact ⟨⟨⟨view,frame.permits,frame,r.abi.2.2.1,r.abi.2.1.trans h.ready.sp,
    keep.vectors.trans h.ready.vectors,platform.trans h.ready.platform.1,
    keep.raw.trans h.ready.platform.2⟩,pc.trans (destination c).2⟩,r.zero,r.nested,r.bound⟩

theorem insertBlock (os : OS) : InsertBlock os := by
  intro c u hu clipped yes
  obtain ⟨s,h,path⟩ := launch hu clipped
  obtain ⟨es,t,r⟩ := c.d.invoke (f := (RangesAdd.ARM64.registered os)) (a := s)
    (childEqual os) childLength h.layout h.admitted
    (h.ready.view.prepared h.args yes) h.ready.view.bytes
  have seen := r.fetches h.layout childLength (kinds (s := s) (t := t)
    (base := c.d.childLoad.actualEntry) (cont := (RangesAdd.ARM64.layout c.d.childLoad s).continuation) r.run)
  exact ⟨t,es,h.returned r,path.append (.add (a := s) r.entered h.layout r.run seen r.done)⟩

theorem total (os : OS) : Total (model os) := bodyTotal (compose (insertBlock os))

theorem linux_equal : LinuxExpected :=
  Total.equal (total .linux) (childEqual .linux)

theorem windows_equal : WindowsExpected :=
  Total.equal (total .windows) (childEqual .windows)

theorem macos_equal : MacosExpected :=
  Total.equal (total .macos) (childEqual .macos)

end Quic.StreamLoss.ARM64
