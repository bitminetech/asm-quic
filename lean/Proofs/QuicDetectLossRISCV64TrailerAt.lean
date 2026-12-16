import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64RingWords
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

structure TrailerAt (a : Invocation) (s : RAMMachine) : Prop extends Initialized a s 182 where
  trailer : HasWord s 5 (trailerPtr (buffers a) a.input.ring)

def trailerAtTrace (p : Buffers) := [event p 176,event p 178,event p 180]

theorem trailerAt_run (e : Loaded l a) (h : RingWords a s) :
    ∃ t, Steps (buffers a).entry (trailerAtTrace (buffers a)) s t ∧ TrailerAt a t := by
  let p := buffers a
  let n := BitVec.ofNat 64 a.input.ring.capacity
  let b := BitVec.ofNat 64 a.input.ring.base
  let off := BitVec.ofNat 64 a.input.ring.trailer
  have pc : At (a := a) l s 176 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  have sh := one_slli (src := 5) (dst := 5) e pc (by decide) (by decide) (by decide)
    n h.capacity 7 rfl
  let u := regStep l.actualEntry 176 s 5 (n <<< 7)
  have cu : At (a := a) l u 178 := sh.2
  have ad := one_add (lhs := 5) (rhs := 6) (dst := 5) e cu (by decide) (by decide) (by decide)
    (by decide) (n <<< 7) b (word_set (by decide) _) (regStep_keeps (h.ringBase) (by decide) (by decide) (by decide)) rfl
  have eq : (n <<< 7)+b = off := (BitVec.add_comm _ _).trans (trailer_offset a.input.ring)
  dsimp only at ad
  rw [eq] at ad
  let v := regStep l.actualEntry 178 u 5 off
  have cv : At (a := a) l v 180 := ad.2
  have plus := one_add (lhs := 5) (rhs := 25) (dst := 5) e cv (by decide) (by decide) (by decide)
    (by decide) off p.state (word_set (by decide) _) (regStep_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) rfl
  dsimp only at plus
  rw [BitVec.add_comm off p.state] at plus
  let t := regStep l.actualEntry 180 v 5 (p.state+off)
  have ct : At (a := a) l t 182 := plus.2
  refine ⟨t,?_,⟨⟨⟨regStep_keeps (regStep_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),ct.frame,h.saved,h.writes⟩,
    by rw [buffer_entry e];exact ct.pc,
    regStep_keeps (regStep_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (regStep_keeps (regStep_keeps (h.index) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (regStep_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    h.scratch.regStep.regStep.regStep,
    regStep_keeps (regStep_keeps (regStep_keeps (h.ptr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),h.view,
    regStep_keeps (regStep_keeps (regStep_keeps (h.number) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)⟩,
    regStep_keeps (regStep_keeps (regStep_keeps (h.delay) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (regStep_keeps (regStep_keeps (h.cutoff) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (regStep_keeps (regStep_keeps (h.latest) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (regStep_keeps (regStep_keeps (h.cursor) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),h.seeds⟩,word_set (by decide) _⟩
  unfold trailerAtTrace event
  rw [buffer_entry e]
  exact sh.1.append (ad.1.append plus.1)

end Quic.DetectLoss.Machine.RISCV64
