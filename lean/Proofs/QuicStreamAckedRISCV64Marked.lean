import Proofs.QuicStreamAckedRISCV64Branch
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


structure Marked (a : Invocation) (s : RAMMachine) : Prop extends Working a s (input a).incoming where
  pc : Located a s 76
  scratch : Scratch s
  view : View (buffers a) (arena a s) (mark (arena a a.initial) (input a))

theorem Branch.no_fin (h : Branch a s) (v : (input a).fin = 0) : Marked a s := by
  have pc := h.pc
  rw [if_pos v] at pc
  refine ⟨h.toWorking,pc,h.scratch,?_⟩
  rw [mark,if_pos v]
  exact h.view

def markTrace (p : Buffers) (k : Nat) : List Event :=
  [event p 60,event p 64 [(.write,ptr p k + 48,8)],event p 66,event p 68,
   event p 70 [(.read,ptr p k + 200,8)],event p 72,event p 74 [(.write,ptr p k + 200,8)]]

theorem mark_run (e : Loaded l a) (h : Branch a s) (fin : (input a).fin ≠ 0) :
    ∃ t, Steps (buffers a).entry (markTrace (buffers a) (input a).stream) s t ∧ Marked a t := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  have atSite : At (a := a) l s 60 := by
    have pc := h.pc
    rw [if_neg fin] at pc
    exact ⟨by rw [← base]; exact pc,h.fixed⟩
  obtain ⟨w1,w2,result,v⟩ := mark_step e h.view fin
  obtain ⟨s60,run60,pc60,m60,r60,w60_2,w60_8,w60_9,w60_12,w60_19,w60_20⟩ :
      ∃ u, Steps l.actualEntry [event p 60] s u ∧
        At (a := a) l u 64 ∧ bytes a u = bytes a s ∧ Scratch u ∧
        HasWord u 2 (frame p) ∧
        HasWord u 8 (streamPtr a) ∧
        HasWord u 9 (p.state) ∧
        HasWord u 12 (markedFlags a) ∧
        HasWord u 19 ((input a).start) ∧
        HasWord u 20 ((input a).incoming.stop) := by
    have step := one_ori (src := 12) (dst := 12) e atSite (by decide) (by decide) (by decide) _ h.flag 32 rfl
    obtain ⟨ran,hNext⟩ := step
    have obs : observe (address l.actualEntry 60) 60 s = event p 60 := by
      unfold event; rw [base]; rfl
    rw [obs] at ran
    exact ⟨_,ran,hNext,rfl, h.scratch.regStep,
      regStep_keeps h.sp (by decide) (by decide) (by decide),
      regStep_keeps h.ptr (by decide) (by decide) (by decide),
      regStep_keeps h.state (by decide) (by decide) (by decide),
      word_set (by decide) _,
      regStep_keeps h.start (by decide) (by decide) (by decide),
      regStep_keeps h.stop (by decide) (by decide) (by decide)⟩
  obtain ⟨s64,run64,pc64,m64,r64,w64_2,w64_8,w64_9,w64_19,w64_20⟩ :
      ∃ u, Steps l.actualEntry [event p 64 [(.write,streamPtr a + 48,8)]] s60 u ∧
        At (a := a) l u 66 ∧ bytes a u = putFlags a (bytes a s) ∧ Scratch u ∧
        HasWord u 2 (frame p) ∧
        HasWord u 8 (streamPtr a) ∧
        HasWord u 9 (p.state) ∧
        HasWord u 19 ((input a).start) ∧
        HasWord u 20 ((input a).incoming.stop) := by
    have grant := (ram_scope e (d := 48) (by decide) (by decide)).2.1
    have step := one_store8 (base := 8) (src := 12) e pc60 (by decide) (by decide) (by decide)
      (streamPtr a) (markedFlags a) (streamPtr a + 48) w60_8 w60_12 48 rfl rfl grant grant.2.1
    obtain ⟨ran,hNext⟩ := step
    have obs : observe (address l.actualEntry 64) 64 s60 = event p 64 [(.write,streamPtr a + 48,8)] := by
      unfold event
      rw [base]
      have atPtr : s60.regs.get? .x8 = some (streamPtr a) := w60_8
      have addr : reg s60 .x8 = streamPtr a := by rw [reg,atPtr]; rfl
      simp only [observe,addr]
    rw [obs] at ran
    exact ⟨_,ran,hNext,storeBytes e (ram_scope e (d := 48) (by decide) (by decide)).2.2 grant 64 (markedFlags a) m60, r60.storeStep,
      store_keeps w60_2 (by decide) (by decide),
      store_keeps w60_8 (by decide) (by decide),
      store_keeps w60_9 (by decide) (by decide),
      store_keeps w60_19 (by decide) (by decide),
      store_keeps w60_20 (by decide) (by decide)⟩
  obtain ⟨s66,run66,pc66,m66,r66,w66_2,w66_8,w66_9,w66_12,w66_19,w66_20⟩ :
      ∃ u, Steps l.actualEntry [event p 66] s64 u ∧
        At (a := a) l u 68 ∧ bytes a u = putFlags a (bytes a s) ∧ Scratch u ∧
        HasWord u 2 (frame p) ∧
        HasWord u 8 (streamPtr a) ∧
        HasWord u 9 (p.state) ∧
        HasWord u 12 (1) ∧
        HasWord u 19 ((input a).start) ∧
        HasWord u 20 ((input a).incoming.stop) := by
    have step := one_addi (src := 0) (dst := 12) e pc64 (by decide) (by decide) (by decide) 0 rfl 1 rfl
    obtain ⟨ran,hNext⟩ := step
    have obs : observe (address l.actualEntry 66) 66 s64 = event p 66 := by
      unfold event; rw [base]; rfl
    rw [obs] at ran
    exact ⟨_,ran,hNext,m64, r64.regStep,
      regStep_keeps w64_2 (by decide) (by decide) (by decide),
      regStep_keeps w64_8 (by decide) (by decide) (by decide),
      regStep_keeps w64_9 (by decide) (by decide) (by decide),
      word_set (by decide) _,
      regStep_keeps w64_19 (by decide) (by decide) (by decide),
      regStep_keeps w64_20 (by decide) (by decide) (by decide)⟩
  obtain ⟨s68,run68,pc68,m68,r68,w68_2,w68_8,w68_9,w68_12,w68_19,w68_20⟩ :
      ∃ u, Steps l.actualEntry [event p 68] s66 u ∧
        At (a := a) l u 70 ∧ bytes a u = putFlags a (bytes a s) ∧ Scratch u ∧
        HasWord u 2 (frame p) ∧
        HasWord u 8 (streamPtr a) ∧
        HasWord u 9 (p.state) ∧
        HasWord u 12 (0x8000000000000000) ∧
        HasWord u 19 ((input a).start) ∧
        HasWord u 20 ((input a).incoming.stop) := by
    have step := one_slli (src := 12) (dst := 12) e pc66 (by decide) (by decide) (by decide) _ w66_12 63 rfl
    obtain ⟨ran,hNext⟩ := step
    have obs : observe (address l.actualEntry 68) 68 s66 = event p 68 := by
      unfold event; rw [base]; rfl
    rw [obs] at ran
    exact ⟨_,ran,hNext,m66, r66.regStep,
      regStep_keeps w66_2 (by decide) (by decide) (by decide),
      regStep_keeps w66_8 (by decide) (by decide) (by decide),
      regStep_keeps w66_9 (by decide) (by decide) (by decide),
      word_set (by decide) _,
      regStep_keeps w66_19 (by decide) (by decide) (by decide),
      regStep_keeps w66_20 (by decide) (by decide) (by decide)⟩
  obtain ⟨s70,run70,pc70,m70,r70,w70_2,w70_8,w70_9,w70_12,w70_14,w70_19,w70_20⟩ :
      ∃ u, Steps l.actualEntry [event p 70 [(.read,streamPtr a + 200,8)]] s68 u ∧
        At (a := a) l u 72 ∧ bytes a u = putFlags a (bytes a s) ∧ Scratch u ∧
        HasWord u 2 (frame p) ∧
        HasWord u 8 (streamPtr a) ∧
        HasWord u 9 (p.state) ∧
        HasWord u 12 (0x8000000000000000) ∧
        HasWord u 14 (wordAt (putFlags a (bytes a s)) (streamPtr a + 200)) ∧
        HasWord u 19 ((input a).start) ∧
        HasWord u 20 ((input a).incoming.stop) := by
    obtain ⟨rd,_,fit⟩ := ram_scope e (d := 200) (by decide) (by decide)
    have step := one_load8 (src := 8) (dst := 14) e pc68 (by decide) (by decide) (by decide)
      _ w68_8 200 rfl (streamPtr a + 200) rfl rd
    dsimp only at step
    have le : mappedBytes (mapping a s68) (streamPtr a + 200) 8 =
        wordAt (putFlags a (bytes a s)) (streamPtr a + 200) := mappedWord fit m68
    rw [le] at step
    obtain ⟨ran,hNext⟩ := step
    have obs : observe (address l.actualEntry 70) 70 s68 = event p 70 [(.read,streamPtr a + 200,8)] := by
      unfold event
      rw [base]
      have atPtr : s68.regs.get? .x8 = some (streamPtr a) := w68_8
      have addr : reg s68 .x8 = streamPtr a := by rw [reg,atPtr]; rfl
      simp only [observe,addr]
    rw [obs] at ran
    exact ⟨_,ran,hNext,m68, r68.regStep,
      regStep_keeps w68_2 (by decide) (by decide) (by decide),
      regStep_keeps w68_8 (by decide) (by decide) (by decide),
      regStep_keeps w68_9 (by decide) (by decide) (by decide),
      regStep_keeps w68_12 (by decide) (by decide) (by decide),
      word_set (by decide) _,
      regStep_keeps w68_19 (by decide) (by decide) (by decide),
      regStep_keeps w68_20 (by decide) (by decide) (by decide)⟩
  obtain ⟨s72,run72,pc72,m72,r72,w72_2,w72_8,w72_9,w72_14,w72_19,w72_20⟩ :
      ∃ u, Steps l.actualEntry [event p 72] s70 u ∧
        At (a := a) l u 74 ∧ bytes a u = putFlags a (bytes a s) ∧ Scratch u ∧
        HasWord u 2 (frame p) ∧
        HasWord u 8 (streamPtr a) ∧
        HasWord u 9 (p.state) ∧
        HasWord u 14 (markedHeader a) ∧
        HasWord u 19 ((input a).start) ∧
        HasWord u 20 ((input a).incoming.stop) := by
    have step := one_or (lhs := 14) (rhs := 12) (dst := 14) e pc70 (by decide)
      (by decide) (by decide) (by decide) _ _ w70_14 w70_12 rfl
    dsimp only at step
    rw [result] at step
    obtain ⟨ran,hNext⟩ := step
    have obs : observe (address l.actualEntry 72) 72 s70 = event p 72 := by
      unfold event; rw [base]; rfl
    rw [obs] at ran
    exact ⟨_,ran,hNext,m70, r70.regStep,
      regStep_keeps w70_2 (by decide) (by decide) (by decide),
      regStep_keeps w70_8 (by decide) (by decide) (by decide),
      regStep_keeps w70_9 (by decide) (by decide) (by decide),
      word_set (by decide) _,
      regStep_keeps w70_19 (by decide) (by decide) (by decide),
      regStep_keeps w70_20 (by decide) (by decide) (by decide)⟩
  obtain ⟨s74,run74,pc74,m74,r74,w74_2,w74_8,w74_9,w74_19,w74_20⟩ :
      ∃ u, Steps l.actualEntry [event p 74 [(.write,streamPtr a + 200,8)]] s72 u ∧
        At (a := a) l u 76 ∧ bytes a u = putHeader a (putFlags a (bytes a s)) ∧ Scratch u ∧
        HasWord u 2 (frame p) ∧
        HasWord u 8 (streamPtr a) ∧
        HasWord u 9 (p.state) ∧
        HasWord u 19 ((input a).start) ∧
        HasWord u 20 ((input a).incoming.stop) := by
    have grant := (ram_scope e (d := 200) (by decide) (by decide)).2.1
    have step := one_store8 (base := 8) (src := 14) e pc72 (by decide) (by decide) (by decide)
      (streamPtr a) (markedHeader a) (streamPtr a + 200) w72_8 w72_14 200 rfl rfl grant grant.2.1
    obtain ⟨ran,hNext⟩ := step
    have obs : observe (address l.actualEntry 74) 74 s72 = event p 74 [(.write,streamPtr a + 200,8)] := by
      unfold event
      rw [base]
      have atPtr : s72.regs.get? .x8 = some (streamPtr a) := w72_8
      have addr : reg s72 .x8 = streamPtr a := by rw [reg,atPtr]; rfl
      simp only [observe,addr]
    rw [obs] at ran
    exact ⟨_,ran,hNext,storeBytes e (ram_scope e (d := 200) (by decide) (by decide)).2.2 grant 74 (markedHeader a) m72, r72.storeStep,
      store_keeps w72_2 (by decide) (by decide),
      store_keeps w72_8 (by decide) (by decide),
      store_keeps w72_9 (by decide) (by decide),
      store_keeps w72_19 (by decide) (by decide),
      store_keeps w72_20 (by decide) (by decide)⟩
  have path := run60.append (run64.append (run66.append (run68.append (run70.append (run72.append (run74))))))
  rw [← base] at path
  refine ⟨s74,path,⟨⟨w74_2,pc74.frame,?_,?_⟩,w74_9,w74_8,w74_19,w74_20⟩,?_,r74,?_⟩
  · rw [m74]; exact h.saved.stateWrite e.geometry (w1.trans w2)
  · rw [m74]; exact h.writes.trans ((w1.trans w2).weaken fun _ => Or.inl)
  · unfold Located; rw [buffer_entry e]; exact pc74.pc
  · unfold arena; rw [m74]; exact v

end Quic.StreamAcked.RISCV64
