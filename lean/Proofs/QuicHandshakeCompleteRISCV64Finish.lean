import Proofs.QuicHandshakeCompleteRISCV64ExitFrame

noncomputable section
namespace Quic.HandshakeComplete.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.HandshakeComplete.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false


variable {a : Invocation} {l : Load .linuxRV} {d : Children l} {s t : RAMMachine}

def finishTrace (p : Buffers) := event p 84 :: returnTrace p

theorem finish_run (e : Loaded l a) (h : Control a s) (pc : AtSite a s 84) :
    ∃ t, Steps (buffers a).entry (finishTrace (buffers a)) s t ∧
      Returned a t ∧ bytes a t = bytes a s := by
  let p := buffers a
  have here : At (a := a) l s 84 := ⟨by rw [← buffer_entry e]; exact pc,h.fixed.1⟩
  have step := one_addi (src := 0) (dst := 10) e here (by decide) (by decide) (by decide)
    0 rfl 0 rfl
  let u := regStep l.actualEntry 84 s 10 0
  have next : At (a := a) l u 86 := step.2
  have c : Control a u :=
    ⟨regStep_keeps h.sp (by decide) (by decide) (by decide),⟨next.frame,
      regStep_keeps h.fixed.2.1 (by decide) (by decide) (by decide),
      regStep_keeps h.fixed.2.2.1 (by decide) (by decide) (by decide),
      regStep_keeps h.fixed.2.2.2 (by decide) (by decide) (by decide)⟩,h.saved,h.writes⟩
  obtain ⟨t,path,done,same⟩ := return_run e c (by rw [buffer_entry e]; exact next.pc)
    (word_set (by decide) _)
  have first : Steps p.entry [event p 84] s u := by
    unfold event
    rw [show p.entry = l.actualEntry from buffer_entry e]
    exact step.1
  exact ⟨_,first.append path,done,same⟩

end Quic.HandshakeComplete.Machine.RISCV64
