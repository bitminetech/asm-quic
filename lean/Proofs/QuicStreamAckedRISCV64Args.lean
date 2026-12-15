import Proofs.QuicStreamAckedRISCV64Pack
import Proofs.QuicStreamAckedGeometry

noncomputable section
namespace Quic.StreamAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

structure AddArgs (a : Invocation) (s : RAMMachine) (i : Nat) (r : Interval) : Prop
    extends Working a s r where
  pc : Located a s i
  listArg : HasWord s 10 (streamPtr a + 200)
  reqArg : HasWord s 11 (slot (buffers a) 80)
  scratch : Scratch s
  packet : Packed (buffers a) (bytes a s) (input a).incoming 6

def argsTrace (p : Buffers) : List Event :=
  [event p 76,event p 80 [(.write,slot p 80,8)],event p 82 [(.write,slot p 88,8)],
   event p 84,event p 86 [(.write,slot p 96,8)],event p 88]

theorem args_run (e : Loaded l a) (h : Marked a s) :
    ∃ t, Steps (buffers a).entry (argsTrace (buffers a)) s t ∧
      AddArgs a t 90 (input a).incoming ∧
      View (buffers a) (arena a t) (mark (arena a a.initial) (input a)) := by
  let p := buffers a
  obtain ⟨packet,saved,writes⟩ := pack_spec e.geometry h.saved (input a).incoming 6
  have base : p.entry = l.actualEntry := buffer_entry e
  have atSite : At (a := a) l s 76 := ⟨by rw [← base]; exact h.pc,h.fixed⟩
  let m1 := written (bytes a s) (slot p 80) (input a).start
  let m2 := written m1 (slot p 88) (input a).incoming.stop
  obtain ⟨s76,run76,pc76,m76,r76,w76_2,w76_8,w76_9,w76_10,w76_19,w76_20⟩ :
      ∃ u, Steps l.actualEntry [event p 76] s u ∧
        At (a := a) l u 80 ∧ bytes a u = bytes a s ∧ Scratch u ∧
        HasWord u 2 (frame p) ∧
        HasWord u 8 (streamPtr a) ∧
        HasWord u 9 (p.state) ∧
        HasWord u 10 (streamPtr a + 200) ∧
        HasWord u 19 ((input a).start) ∧
        HasWord u 20 ((input a).incoming.stop) := by
    have step := one_addi (src := 8) (dst := 10) e atSite (by decide) (by decide) (by decide) _ h.ptr 200 rfl
    obtain ⟨ran,hNext⟩ := step
    have obs : observe (address l.actualEntry 76) 76 s = event p 76 := by
      unfold event; rw [base]; rfl
    rw [obs] at ran
    exact ⟨_,ran,hNext,rfl, h.scratch.regStep,
      regStep_keeps h.sp (by decide) (by decide) (by decide),
      regStep_keeps h.ptr (by decide) (by decide) (by decide),
      regStep_keeps h.state (by decide) (by decide) (by decide),
      word_set (by decide) _,
      regStep_keeps h.start (by decide) (by decide) (by decide),
      regStep_keeps h.stop (by decide) (by decide) (by decide)⟩
  obtain ⟨s80,run80,pc80,m80,r80,w80_2,w80_8,w80_9,w80_10,w80_19,w80_20⟩ :
      ∃ u, Steps l.actualEntry [event p 80 [(.write,slot p 80,8)]] s76 u ∧
        At (a := a) l u 82 ∧ bytes a u = m1 ∧ Scratch u ∧
        HasWord u 2 (frame p) ∧
        HasWord u 8 (streamPtr a) ∧
        HasWord u 9 (p.state) ∧
        HasWord u 10 (streamPtr a + 200) ∧
        HasWord u 19 ((input a).start) ∧
        HasWord u 20 ((input a).incoming.stop) := by
    have grant := (stackScope e 80 (by decide) (by decide)).2
    have step := one_store8 (base := 2) (src := 19) e pc76 (by decide) (by decide) (by decide)
      (frame p) ((input a).start) (slot p 80) w76_2 w76_19 80 rfl rfl grant grant.2.1
    obtain ⟨ran,hNext⟩ := step
    have obs : observe (address l.actualEntry 80) 80 s76 = event p 80 [(.write,slot p 80,8)] := by
      unfold event
      rw [base]
      have atPtr : s76.regs.get? .x2 = some (frame p) := w76_2
      have addr : reg s76 .x2 = frame p := by rw [reg,atPtr]; rfl
      simp only [observe,addr]; rfl
    rw [obs] at ran
    exact ⟨_,ran,hNext,storeBytes e (stackFit e.geometry (d := 80) (by decide)).2.2 grant 80 ((input a).start) m76, r76.storeStep,
      store_keeps w76_2 (by decide) (by decide),
      store_keeps w76_8 (by decide) (by decide),
      store_keeps w76_9 (by decide) (by decide),
      store_keeps w76_10 (by decide) (by decide),
      store_keeps w76_19 (by decide) (by decide),
      store_keeps w76_20 (by decide) (by decide)⟩
  obtain ⟨s82,run82,pc82,m82,r82,w82_2,w82_8,w82_9,w82_10,w82_19,w82_20⟩ :
      ∃ u, Steps l.actualEntry [event p 82 [(.write,slot p 88,8)]] s80 u ∧
        At (a := a) l u 84 ∧ bytes a u = m2 ∧ Scratch u ∧
        HasWord u 2 (frame p) ∧
        HasWord u 8 (streamPtr a) ∧
        HasWord u 9 (p.state) ∧
        HasWord u 10 (streamPtr a + 200) ∧
        HasWord u 19 ((input a).start) ∧
        HasWord u 20 ((input a).incoming.stop) := by
    have grant := (stackScope e 88 (by decide) (by decide)).2
    have step := one_store8 (base := 2) (src := 20) e pc80 (by decide) (by decide) (by decide)
      (frame p) ((input a).incoming.stop) (slot p 88) w80_2 w80_20 88 rfl rfl grant grant.2.1
    obtain ⟨ran,hNext⟩ := step
    have obs : observe (address l.actualEntry 82) 82 s80 = event p 82 [(.write,slot p 88,8)] := by
      unfold event
      rw [base]
      have atPtr : s80.regs.get? .x2 = some (frame p) := w80_2
      have addr : reg s80 .x2 = frame p := by rw [reg,atPtr]; rfl
      simp only [observe,addr]; rfl
    rw [obs] at ran
    exact ⟨_,ran,hNext,storeBytes e (stackFit e.geometry (d := 88) (by decide)).2.2 grant 82 ((input a).incoming.stop) m80, r80.storeStep,
      store_keeps w80_2 (by decide) (by decide),
      store_keeps w80_8 (by decide) (by decide),
      store_keeps w80_9 (by decide) (by decide),
      store_keeps w80_10 (by decide) (by decide),
      store_keeps w80_19 (by decide) (by decide),
      store_keeps w80_20 (by decide) (by decide)⟩
  obtain ⟨s84,run84,pc84,m84,r84,w84_2,w84_8,w84_9,w84_10,w84_12,w84_19,w84_20⟩ :
      ∃ u, Steps l.actualEntry [event p 84] s82 u ∧
        At (a := a) l u 86 ∧ bytes a u = m2 ∧ Scratch u ∧
        HasWord u 2 (frame p) ∧
        HasWord u 8 (streamPtr a) ∧
        HasWord u 9 (p.state) ∧
        HasWord u 10 (streamPtr a + 200) ∧
        HasWord u 12 (6) ∧
        HasWord u 19 ((input a).start) ∧
        HasWord u 20 ((input a).incoming.stop) := by
    have step := one_addi (src := 0) (dst := 12) e pc82 (by decide) (by decide) (by decide) 0 rfl 6 rfl
    obtain ⟨ran,hNext⟩ := step
    have obs : observe (address l.actualEntry 84) 84 s82 = event p 84 := by
      unfold event; rw [base]; rfl
    rw [obs] at ran
    exact ⟨_,ran,hNext,m82, r82.regStep,
      regStep_keeps w82_2 (by decide) (by decide) (by decide),
      regStep_keeps w82_8 (by decide) (by decide) (by decide),
      regStep_keeps w82_9 (by decide) (by decide) (by decide),
      regStep_keeps w82_10 (by decide) (by decide) (by decide),
      word_set (by decide) _,
      regStep_keeps w82_19 (by decide) (by decide) (by decide),
      regStep_keeps w82_20 (by decide) (by decide) (by decide)⟩
  obtain ⟨s86,run86,pc86,m86,r86,w86_2,w86_8,w86_9,w86_10,w86_19,w86_20⟩ :
      ∃ u, Steps l.actualEntry [event p 86 [(.write,slot p 96,8)]] s84 u ∧
        At (a := a) l u 88 ∧ bytes a u = pack p (bytes a s) (input a).incoming 6 ∧ Scratch u ∧
        HasWord u 2 (frame p) ∧
        HasWord u 8 (streamPtr a) ∧
        HasWord u 9 (p.state) ∧
        HasWord u 10 (streamPtr a + 200) ∧
        HasWord u 19 ((input a).start) ∧
        HasWord u 20 ((input a).incoming.stop) := by
    have grant := (stackScope e 96 (by decide) (by decide)).2
    have step := one_store8 (base := 2) (src := 12) e pc84 (by decide) (by decide) (by decide)
      (frame p) (6) (slot p 96) w84_2 w84_12 96 rfl rfl grant grant.2.1
    obtain ⟨ran,hNext⟩ := step
    have obs : observe (address l.actualEntry 86) 86 s84 = event p 86 [(.write,slot p 96,8)] := by
      unfold event
      rw [base]
      have atPtr : s84.regs.get? .x2 = some (frame p) := w84_2
      have addr : reg s84 .x2 = frame p := by rw [reg,atPtr]; rfl
      simp only [observe,addr]; rfl
    rw [obs] at ran
    exact ⟨_,ran,hNext,storeBytes e (stackFit e.geometry (d := 96) (by decide)).2.2 grant 86 (6) m84, r84.storeStep,
      store_keeps w84_2 (by decide) (by decide),
      store_keeps w84_8 (by decide) (by decide),
      store_keeps w84_9 (by decide) (by decide),
      store_keeps w84_10 (by decide) (by decide),
      store_keeps w84_19 (by decide) (by decide),
      store_keeps w84_20 (by decide) (by decide)⟩
  obtain ⟨s88,run88,pc88,m88,r88,w88_2,w88_8,w88_9,w88_10,w88_11,w88_19,w88_20⟩ :
      ∃ u, Steps l.actualEntry [event p 88] s86 u ∧
        At (a := a) l u 90 ∧ bytes a u = pack p (bytes a s) (input a).incoming 6 ∧ Scratch u ∧
        HasWord u 2 (frame p) ∧
        HasWord u 8 (streamPtr a) ∧
        HasWord u 9 (p.state) ∧
        HasWord u 10 (streamPtr a + 200) ∧
        HasWord u 11 (slot p 80) ∧
        HasWord u 19 ((input a).start) ∧
        HasWord u 20 ((input a).incoming.stop) := by
    have step := one_addi (src := 2) (dst := 11) e pc86 (by decide) (by decide) (by decide) _ w86_2 80 rfl
    obtain ⟨ran,hNext⟩ := step
    have obs : observe (address l.actualEntry 88) 88 s86 = event p 88 := by
      unfold event; rw [base]; rfl
    rw [obs] at ran
    exact ⟨_,ran,hNext,m86, r86.regStep,
      regStep_keeps w86_2 (by decide) (by decide) (by decide),
      regStep_keeps w86_8 (by decide) (by decide) (by decide),
      regStep_keeps w86_9 (by decide) (by decide) (by decide),
      regStep_keeps w86_10 (by decide) (by decide) (by decide),
      word_set (by decide) _,
      regStep_keeps w86_19 (by decide) (by decide) (by decide),
      regStep_keeps w86_20 (by decide) (by decide) (by decide)⟩
  have path := run76.append (run80.append (run82.append (run84.append (run86.append (run88)))))
  rw [← base] at path
  refine ⟨s88,path,⟨⟨⟨w88_2,pc88.frame,?_,?_⟩,w88_9,w88_8,w88_19,w88_20⟩,
    ?_,w88_10,w88_11,r88,?_⟩,?_⟩
  · rw [m88]; exact saved
  · rw [m88]; exact h.writes.trans (writes.weaken fun _ => Or.inr)
  · unfold Located; rw [buffer_entry e]; exact pc88.pc
  · rw [m88]; exact packet
  · unfold arena; rw [m88]; exact View.trans (writes.state e.geometry) h.view

end Quic.StreamAcked.RISCV64
