import Proofs.QuicStreamAckedX86Stage
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.RangesAdd (plan wellFormed)
open Quic.StreamAdvance (pending frontier)
variable {d : Children l} {r : Interval} {m : Bytes} {xs : List Interval}

def advanceSite (b : Bool) : Site := if b then .drain else .advance

structure MovingArgs (a : Invocation os) (b : Bool) (s : Cpu) (r : Interval) : Prop
    extends Working a s r where
  pc : Located a s (callOffset (advanceSite b))
  stateArg : s.regs.rdi = (buffers a).state
  offsetArg : s.regs.rsi = ((buffers a).offsetPtr os.profile)

def movingTrace (p : Buffers) (b : Bool) : List Event :=
  if b then [⟨addr p.entry 156,5,[(.read,frame p + 32,8)]⟩,⟨addr p.entry 161,5,[]⟩]
  else [⟨addr p.entry 195,5,[(.read,frame p + 32,8)]⟩,⟨addr p.entry 200,5,[]⟩]

theorem movingSafe (g : Geometry os.profile p) (b : Bool) :
    ∀ ev ∈ movingTrace p b, allowed os.profile p ev := by
  intro ev mem
  cases b <;> simp [movingTrace] at mem <;> rcases mem with rfl|rfl
  · apply siteBound g 195 5 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 32 8 (by decide) (by decide))))
  · apply siteBound g 200 5 (by decide) (by decide);simp
  · apply siteBound g 156 5 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 32 8 (by decide) (by decide))))
  · apply siteBound g 161 5 (by decide) (by decide);simp

private theorem moving195 (e : Loaded l a) (targets : Targets (buffers a))
    (h : Checkpoint a s r 195) :
    ∃ t, Steps (buffers a).entry [⟨addr (buffers a).entry 195,5,[(.read,frame (buffers a) + 32,8)]⟩,⟨addr (buffers a).entry 200,5,[]⟩] s t ∧
      MovingArgs a false t r ∧ arena a t = arena a s := by
  let p := buffers a
  let u := scalar p.entry s 195
  let t := scalar p.entry u 200
  have run := scalarStep (s := s) 195 (by decide) (h.image e) h.pc h.running
      (canonical_code e) targets.add targets.advance targets.lost
      (by intro bad; exact False.elim ((by decide : (195 : Nat) ≠ 222) bad))
    (scalarStep (s := u) 200 (by decide) (h.image e) rfl h.running
      (canonical_code e) targets.add targets.advance targets.lost
      (by intro bad; exact False.elim ((by decide : (200 : Nat) ≠ 222) bad)) (.stop t))
  refine ⟨t,?_,⟨⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,h.ptr,h.start,h.stop,h.list⟩,rfl,?_,?_⟩,rfl⟩
  · simpa only [observe,h.sp,p] using run
  · change s.mem.readSize .q (s.regs.rsp + 32) = _
    rw [h.sp];exact h.saved.state
  · change s.regs.rsp + 24 = _
    rw [h.sp,Buffers.offsetPtr,arg_eq]

private theorem moving156 (e : Loaded l a) (targets : Targets (buffers a))
    (h : Checkpoint a s r 156) :
    ∃ t, Steps (buffers a).entry [⟨addr (buffers a).entry 156,5,[(.read,frame (buffers a) + 32,8)]⟩,⟨addr (buffers a).entry 161,5,[]⟩] s t ∧
      MovingArgs a true t r ∧ arena a t = arena a s := by
  let p := buffers a
  let u := scalar p.entry s 156
  let t := scalar p.entry u 161
  have run := scalarStep (s := s) 156 (by decide) (h.image e) h.pc h.running
      (canonical_code e) targets.add targets.advance targets.lost
      (by intro bad; exact False.elim ((by decide : (156 : Nat) ≠ 222) bad))
    (scalarStep (s := u) 161 (by decide) (h.image e) rfl h.running
      (canonical_code e) targets.add targets.advance targets.lost
      (by intro bad; exact False.elim ((by decide : (161 : Nat) ≠ 222) bad)) (.stop t))
  refine ⟨t,?_,⟨⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,h.ptr,h.start,h.stop,h.list⟩,rfl,?_,?_⟩,rfl⟩
  · simpa only [observe,h.sp,p] using run
  · change s.mem.readSize .q (s.regs.rsp + 32) = _
    rw [h.sp];exact h.saved.state
  · change s.regs.rsp + 24 = _
    rw [h.sp,Buffers.offsetPtr,arg_eq]

theorem moving_run (e : Loaded l a) (targets : Targets (buffers a)) (b : Bool)
    (h : Checkpoint a s r (if b then 156 else 195)) :
    ∃ t, Steps (buffers a).entry (movingTrace (buffers a) b) s t ∧
      MovingArgs a b t r ∧ arena a t = arena a s := by
  cases b
  · exact moving195 e targets h
  · exact moving156 e targets h

end Quic.StreamAcked.X86_64
