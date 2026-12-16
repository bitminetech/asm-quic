import Proofs.QuicRefLostRISCV64Dispatch
import Proofs.QuicRefLostGeometry

noncomputable section
namespace Quic.RefLost.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



def cryptoExit (p : Buffers) : List Event :=
  event p 100 :: returnTrace p

theorem exit_crypto (e : Loaded l a) (h : Control a s)
    (temps : StreamAdvance.RISCV64.Scratch s) (here : s.regs.get? .PC = some (address (buffers a).entry 100)) :
    ∃ t, Steps (buffers a).entry (cryptoExit (buffers a)) s t ∧
      Returned a t ∧ bytes a t = bytes a s := by
  let p := buffers a
  have start : At (a := a) l s 100 := ⟨by rw [← buffer_entry e]; exact here,h.fixed⟩
  have jump := one_jal (dest := 246) e start (by decide) 146 rfl
    (pc_relative _ _ (by decide)) (by decide)
  let u := jumpStep l.actualEntry 100 s (address l.actualEntry 246)
  have keep : Control a u :=
    ⟨jump_keeps h.sp (by decide) (by decide),jump.2.frame,h.saved,h.writes⟩
  have present : StreamAdvance.RISCV64.Scratch u :=
    ((temps.putReg _ _).putReg _ _).putReg _ _
  obtain ⟨t,tail,ret,mem⟩ := return_run e keep (by rw [buffer_entry e];exact jump.2.pc) present
  have path : Steps p.entry [event p 100] s u := by
    unfold event
    rw [show p.entry = l.actualEntry from buffer_entry e]
    exact jump.1
  exact ⟨t,path.append tail,ret,mem⟩

def retireExit (p : Buffers) : List Event :=
  event p 146 :: returnTrace p

theorem exit_retire (e : Loaded l a) (h : Control a s)
    (temps : StreamAdvance.RISCV64.Scratch s) (here : s.regs.get? .PC = some (address (buffers a).entry 146)) :
    ∃ t, Steps (buffers a).entry (retireExit (buffers a)) s t ∧
      Returned a t ∧ bytes a t = bytes a s := by
  let p := buffers a
  have start : At (a := a) l s 146 := ⟨by rw [← buffer_entry e]; exact here,h.fixed⟩
  have jump := one_jal (dest := 246) e start (by decide) 100 rfl
    (pc_relative _ _ (by decide)) (by decide)
  let u := jumpStep l.actualEntry 146 s (address l.actualEntry 246)
  have keep : Control a u :=
    ⟨jump_keeps h.sp (by decide) (by decide),jump.2.frame,h.saved,h.writes⟩
  have present : StreamAdvance.RISCV64.Scratch u :=
    ((temps.putReg _ _).putReg _ _).putReg _ _
  obtain ⟨t,tail,ret,mem⟩ := return_run e keep (by rw [buffer_entry e];exact jump.2.pc) present
  have path : Steps p.entry [event p 146] s u := by
    unfold event
    rw [show p.entry = l.actualEntry from buffer_entry e]
    exact jump.1
  exact ⟨t,path.append tail,ret,mem⟩

def streamExit (p : Buffers) : List Event :=
  event p 222 :: returnTrace p

theorem exit_stream (e : Loaded l a) (h : Control a s)
    (temps : StreamAdvance.RISCV64.Scratch s) (here : s.regs.get? .PC = some (address (buffers a).entry 222)) :
    ∃ t, Steps (buffers a).entry (streamExit (buffers a)) s t ∧
      Returned a t ∧ bytes a t = bytes a s := by
  let p := buffers a
  have start : At (a := a) l s 222 := ⟨by rw [← buffer_entry e]; exact here,h.fixed⟩
  have jump := one_jal (dest := 246) e start (by decide) 24 rfl
    (pc_relative _ _ (by decide)) (by decide)
  let u := jumpStep l.actualEntry 222 s (address l.actualEntry 246)
  have keep : Control a u :=
    ⟨jump_keeps h.sp (by decide) (by decide),jump.2.frame,h.saved,h.writes⟩
  have present : StreamAdvance.RISCV64.Scratch u :=
    ((temps.putReg _ _).putReg _ _).putReg _ _
  obtain ⟨t,tail,ret,mem⟩ := return_run e keep (by rw [buffer_entry e];exact jump.2.pc) present
  have path : Steps p.entry [event p 222] s u := by
    unfold event
    rw [show p.entry = l.actualEntry from buffer_entry e]
    exact jump.1
  exact ⟨t,path.append tail,ret,mem⟩

def flagExit (p : Buffers) : List Event :=
  event p 232 :: returnTrace p

theorem exit_flag (e : Loaded l a) (h : Control a s)
    (temps : StreamAdvance.RISCV64.Scratch s) (here : s.regs.get? .PC = some (address (buffers a).entry 232)) :
    ∃ t, Steps (buffers a).entry (flagExit (buffers a)) s t ∧
      Returned a t ∧ bytes a t = bytes a s := by
  let p := buffers a
  have start : At (a := a) l s 232 := ⟨by rw [← buffer_entry e]; exact here,h.fixed⟩
  have jump := one_jal (dest := 246) e start (by decide) 14 rfl
    (pc_relative _ _ (by decide)) (by decide)
  let u := jumpStep l.actualEntry 232 s (address l.actualEntry 246)
  have keep : Control a u :=
    ⟨jump_keeps h.sp (by decide) (by decide),jump.2.frame,h.saved,h.writes⟩
  have present : StreamAdvance.RISCV64.Scratch u :=
    ((temps.putReg _ _).putReg _ _).putReg _ _
  obtain ⟨t,tail,ret,mem⟩ := return_run e keep (by rw [buffer_entry e];exact jump.2.pc) present
  have path : Steps p.entry [event p 232] s u := by
    unfold event
    rw [show p.entry = l.actualEntry from buffer_entry e]
    exact jump.1
  exact ⟨t,path.append tail,ret,mem⟩

end Quic.RefLost.RISCV64
