import Proofs.QuicStreamLostX86_64Extra
namespace Quic.StreamLoss.X86_64
open X86 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : Cpu}

open Quic.CrxTouches.Registered (Obs)

theorem childEqual (os : OS) : Quic.Baseline.Equal (RangesAdd.Registered.requirements (RangesAdd.X86_64.registered os)) := by
  cases os with
  | linux => exact RangesAdd.X86_64.linux_equal
  | windows => exact RangesAdd.X86_64.windows_equal
  | macos => exact RangesAdd.X86_64.macos_equal

theorem Launched.returned {es : List Obs} (h : Launched c s)
    (r : ChildResult c.d (RangesAdd.X86_64.registered os) s es t) : Reached c t es := by
  have view : View c c.d.output 6 t :=
    r.restore (childEqual os) h.layout h.args h.view
  have pc : t.rip = (RangesAdd.X86_64.layout c.d.childLoad s).continuation := r.abi.1
  rw [h.layout] at pc
  have sp : t.regs.rsp = fp c.d.b := by
    have ret : t.regs.rsp = s.regs.rsp + 8 := r.abi.2.1
    rw [ret,h.sp];simp only [frame,fp];bv_omega
  have ambient := kept (base := c.d.childLoad.actualEntry)
    (cont := (RangesAdd.X86_64.layout c.d.childLoad s).continuation) (s := s) (t := t) r.run
  exact ⟨⟨⟨view,view.images,view.outside,r.abi.2.2.1,sp,ambient.trans h.ambient⟩,
    pc.trans (destination c).2⟩,r.zero,r.nested,r.bound⟩

theorem insertBlock (os : OS) : InsertBlock os := by
  intro c u hu clipped yes
  obtain ⟨s,h,path⟩ := launch hu clipped
  obtain ⟨es,t,r⟩ := c.d.invoke (f := (RangesAdd.X86_64.registered os)) (a := s)
    (childEqual os) childLength h.layout h.admitted
    (h.view.prepared h.args yes) h.view.bytes
  have seen := r.fetches h.layout childLength (kinds (s := s) (t := t)
    (base := c.d.childLoad.actualEntry) (cont := (RangesAdd.X86_64.layout c.d.childLoad s).continuation) r.run)
  exact ⟨t,es,h.returned r,path.append (.add (a := s) r.entered h.layout r.run seen r.done)⟩

theorem total (os : OS) : Total (model os) := bodyTotal (compose (insertBlock os))

theorem linux_equal : LinuxExpected :=
  Total.equal (total .linux) (childEqual .linux)

theorem windows_equal : WindowsExpected :=
  Total.equal (total .windows) (childEqual .windows)

theorem macos_equal : MacosExpected :=
  Total.equal (total .macos) (childEqual .macos)

end Quic.StreamLoss.X86_64
