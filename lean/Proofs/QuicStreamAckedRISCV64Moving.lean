import Proofs.QuicStreamAckedRISCV64Stage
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

open Quic.RangesAdd (plan wellFormed)
open Quic.StreamAdvance (pending frontier)
variable {d : Children l} {r : Interval} {m : Bytes} {xs : List Interval}

def advanceSite (b : Bool) : Site := if b then .drain else .advance

structure MovingArgs (a : Invocation) (b : Bool) (s : RAMMachine) (r : Interval) : Prop
    extends Working a s r where
  pc : Located a s (callOffset (advanceSite b))
  stateArg : HasWord s 10 (buffers a).state
  offsetArg : HasWord s 11 ((buffers a).offsetPtr .linuxRV)
  scratch : Scratch s

def movingTrace (p : Buffers) (b : Bool) : List Event :=
  if b then [event p 146,event p 148]
  else [event p 170,event p 172]

theorem movingSafe (g : Geometry .linuxRV p) (b : Bool) :
    ∀ ev ∈ movingTrace p b, allowed .linuxRV p ev := by
  intro ev mem
  cases b <;> simp [movingTrace] at mem <;> rcases mem with rfl|rfl
  · apply siteBound g 170 (by decide);simp
  · apply siteBound g 172 (by decide);simp
  · apply siteBound g 146 (by decide);simp
  · apply siteBound g 148 (by decide);simp

private theorem moving170 (e : Loaded l a)
    (h : Checkpoint a s r 170) :
    ∃ t, Steps (buffers a).entry [event (buffers a) 170,event (buffers a) 172] s t ∧
      MovingArgs a false t r ∧ arena a t = arena a s := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  have atSite : At (a := a) l s 170 := ⟨by rw [← base]; exact h.pc,h.fixed⟩
  obtain ⟨s170,run170,pc170,m170,r170,w170_2,w170_8,w170_9,w170_10,w170_19,w170_20⟩ :
      ∃ u, Steps l.actualEntry [event p 170] s u ∧
        At (a := a) l u 172 ∧ bytes a u = bytes a s ∧ Scratch u ∧
        HasWord u 2 (frame p) ∧
        HasWord u 8 (streamPtr a) ∧
        HasWord u 9 (p.state) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 19 (r.start) ∧
        HasWord u 20 (r.stop) := by
    have step := one_add (lhs := 0) (rhs := 9) (dst := 10) e atSite (by decide) (by decide)
      (by decide) (by decide) 0 _ rfl h.state rfl
    dsimp only at step
    rw [show (0 : Address) + p.state = p.state by simp] at step
    obtain ⟨ran,hNext⟩ := step
    have obs : observe (address l.actualEntry 170) 170 s = event p 170 := by
      unfold event; rw [base]; rfl
    rw [obs] at ran
    exact ⟨_,ran,hNext,rfl, h.scratch.regStep,
      regStep_keeps h.sp (by decide) (by decide) (by decide),
      regStep_keeps h.ptr (by decide) (by decide) (by decide),
      regStep_keeps h.state (by decide) (by decide) (by decide),
      word_set (by decide) _,
      regStep_keeps h.start (by decide) (by decide) (by decide),
      regStep_keeps h.stop (by decide) (by decide) (by decide)⟩
  obtain ⟨s172,run172,pc172,m172,r172,w172_2,w172_8,w172_9,w172_10,w172_11,w172_19,w172_20⟩ :
      ∃ u, Steps l.actualEntry [event p 172] s170 u ∧
        At (a := a) l u 174 ∧ bytes a u = bytes a s ∧ Scratch u ∧
        HasWord u 2 (frame p) ∧
        HasWord u 8 (streamPtr a) ∧
        HasWord u 9 (p.state) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 11 (slot p 104) ∧
        HasWord u 19 (r.start) ∧
        HasWord u 20 (r.stop) := by
    have step := one_addi (src := 2) (dst := 11) e pc170 (by decide) (by decide) (by decide) _ w170_2 104 rfl
    obtain ⟨ran,hNext⟩ := step
    have obs : observe (address l.actualEntry 172) 172 s170 = event p 172 := by
      unfold event; rw [base]; rfl
    rw [obs] at ran
    exact ⟨_,ran,hNext,m170, r170.regStep,
      regStep_keeps w170_2 (by decide) (by decide) (by decide),
      regStep_keeps w170_8 (by decide) (by decide) (by decide),
      regStep_keeps w170_9 (by decide) (by decide) (by decide),
      regStep_keeps w170_10 (by decide) (by decide) (by decide),
      word_set (by decide) _,
      regStep_keeps w170_19 (by decide) (by decide) (by decide),
      regStep_keeps w170_20 (by decide) (by decide) (by decide)⟩
  have path := run170.append (run172)
  rw [← base] at path
  refine ⟨s172,path,⟨⟨⟨w172_2,pc172.frame,?_,?_⟩,w172_9,w172_8,w172_19,w172_20⟩,
    ?_,w172_10,?_,r172⟩,?_⟩
  · rw [m172];exact h.saved
  · rw [m172];exact h.writes
  · unfold Located; rw [buffer_entry e];exact pc172.pc
  · rw [Buffers.offsetPtr,arg_eq,slot,BitVec.add_assoc];exact w172_11
  · unfold arena;rw [m172]

private theorem moving146 (e : Loaded l a)
    (h : Checkpoint a s r 146) :
    ∃ t, Steps (buffers a).entry [event (buffers a) 146,event (buffers a) 148] s t ∧
      MovingArgs a true t r ∧ arena a t = arena a s := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  have atSite : At (a := a) l s 146 := ⟨by rw [← base]; exact h.pc,h.fixed⟩
  obtain ⟨s146,run146,pc146,m146,r146,w146_2,w146_8,w146_9,w146_10,w146_19,w146_20⟩ :
      ∃ u, Steps l.actualEntry [event p 146] s u ∧
        At (a := a) l u 148 ∧ bytes a u = bytes a s ∧ Scratch u ∧
        HasWord u 2 (frame p) ∧
        HasWord u 8 (streamPtr a) ∧
        HasWord u 9 (p.state) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 19 (r.start) ∧
        HasWord u 20 (r.stop) := by
    have step := one_add (lhs := 0) (rhs := 9) (dst := 10) e atSite (by decide) (by decide)
      (by decide) (by decide) 0 _ rfl h.state rfl
    dsimp only at step
    rw [show (0 : Address) + p.state = p.state by simp] at step
    obtain ⟨ran,hNext⟩ := step
    have obs : observe (address l.actualEntry 146) 146 s = event p 146 := by
      unfold event; rw [base]; rfl
    rw [obs] at ran
    exact ⟨_,ran,hNext,rfl, h.scratch.regStep,
      regStep_keeps h.sp (by decide) (by decide) (by decide),
      regStep_keeps h.ptr (by decide) (by decide) (by decide),
      regStep_keeps h.state (by decide) (by decide) (by decide),
      word_set (by decide) _,
      regStep_keeps h.start (by decide) (by decide) (by decide),
      regStep_keeps h.stop (by decide) (by decide) (by decide)⟩
  obtain ⟨s148,run148,pc148,m148,r148,w148_2,w148_8,w148_9,w148_10,w148_11,w148_19,w148_20⟩ :
      ∃ u, Steps l.actualEntry [event p 148] s146 u ∧
        At (a := a) l u 150 ∧ bytes a u = bytes a s ∧ Scratch u ∧
        HasWord u 2 (frame p) ∧
        HasWord u 8 (streamPtr a) ∧
        HasWord u 9 (p.state) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 11 (slot p 104) ∧
        HasWord u 19 (r.start) ∧
        HasWord u 20 (r.stop) := by
    have step := one_addi (src := 2) (dst := 11) e pc146 (by decide) (by decide) (by decide) _ w146_2 104 rfl
    obtain ⟨ran,hNext⟩ := step
    have obs : observe (address l.actualEntry 148) 148 s146 = event p 148 := by
      unfold event; rw [base]; rfl
    rw [obs] at ran
    exact ⟨_,ran,hNext,m146, r146.regStep,
      regStep_keeps w146_2 (by decide) (by decide) (by decide),
      regStep_keeps w146_8 (by decide) (by decide) (by decide),
      regStep_keeps w146_9 (by decide) (by decide) (by decide),
      regStep_keeps w146_10 (by decide) (by decide) (by decide),
      word_set (by decide) _,
      regStep_keeps w146_19 (by decide) (by decide) (by decide),
      regStep_keeps w146_20 (by decide) (by decide) (by decide)⟩
  have path := run146.append (run148)
  rw [← base] at path
  refine ⟨s148,path,⟨⟨⟨w148_2,pc148.frame,?_,?_⟩,w148_9,w148_8,w148_19,w148_20⟩,
    ?_,w148_10,?_,r148⟩,?_⟩
  · rw [m148];exact h.saved
  · rw [m148];exact h.writes
  · unfold Located; rw [buffer_entry e];exact pc148.pc
  · rw [Buffers.offsetPtr,arg_eq,slot,BitVec.add_assoc];exact w148_11
  · unfold arena;rw [m148]

theorem moving_run (e : Loaded l a) (b : Bool)
    (h : Checkpoint a s r (if b then 146 else 170)) :
    ∃ t, Steps (buffers a).entry (movingTrace (buffers a) b) s t ∧
      MovingArgs a b t r ∧ arena a t = arena a s := by
  cases b
  · exact moving170 e h
  · exact moving146 e h

end Quic.StreamAcked.RISCV64
