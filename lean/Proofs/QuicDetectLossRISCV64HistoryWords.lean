import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64TrailerAt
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

structure HistoryWords (a : Invocation) (s : RAMMachine) : Prop extends Initialized a s 192 where
  history : HasWord s 5 (historyPtr (buffers a) a.input.ring)
  count : HasWord s 6 (BitVec.ofNat 64 a.input.x.history.length)

def historyWordsTrace (p : Buffers) (b : Address) :=
  [event p 182 [(.read,b+16,8)],event p 186 [(.read,b,8)],event p 190]

theorem historyWords_run (e : Loaded l a) (valid : a.input.x.space ≤ 2) (ne : a.input.x.occupied ≠ [])
    (h : TrailerAt a s) :
    ∃ t, Steps (buffers a).entry (historyWordsTrace (buffers a) (trailerPtr (buffers a) a.input.ring)) s t ∧
      HistoryWords a t := by
  let p := buffers a
  let b := trailerPtr p a.input.ring
  let n := BitVec.ofNat 64 a.input.x.history.length
  let pos := BitVec.ofNat 64 a.input.ring.historyBase
  obtain ⟨f,g⟩ := a.input.trailerFields valid ne
  have pc : At (a := a) l s 182 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  have scope : canRead p (b+16) 8 := ⟨by decide,g.aligned e.geometry,.inl (g.area e.geometry)⟩
  have rd := one_load8 (src := 5) (dst := 6) e pc (by decide) (by decide) (by decide)
    b h.trailer 16 rfl (b+16) rfl scope
  have val : mappedBytes (mapping a s) (b+16) 8 = n :=
    (prior_word h.view e g).trans (a.input.historyLength valid ne)
  dsimp only at rd
  rw [val] at rd
  let u := regStep l.actualEntry 182 s 6 n
  have cu : At (a := a) l u 186 := rd.2
  have scope' : canRead p b 8 := ⟨by decide,f.aligned e.geometry,.inl (f.area e.geometry)⟩
  have ptr : HasWord u 5 b := regStep_keeps (h.trailer) (by decide) (by decide) (by decide)
  have rd' := one_load8 (src := 5) (dst := 5) e cu (by decide) (by decide) (by decide)
    b ptr 0 rfl b (by exact BitVec.add_zero b) scope'
  have val' : mappedBytes (mapping a u) b 8 = pos :=
    (prior_word (s := u) h.view e f).trans (a.input.historyBase valid ne)
  dsimp only at rd'
  rw [val'] at rd'
  let v := regStep l.actualEntry 186 u 5 pos
  have cv : At (a := a) l v 190 := rd'.2
  have plus := one_add (lhs := 5) (rhs := 25) (dst := 5) e cv (by decide) (by decide) (by decide)
    (by decide) pos p.state (word_set (by decide) _) (regStep_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) rfl
  dsimp only at plus
  rw [BitVec.add_comm pos p.state] at plus
  let t := regStep l.actualEntry 190 v 5 (p.state+pos)
  have ct : At (a := a) l t 192 := plus.2
  have count : HasWord u 6 n := word_set (by decide) _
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
    regStep_keeps (regStep_keeps (regStep_keeps (h.cursor) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),h.seeds⟩,word_set (by decide) _,regStep_keeps (regStep_keeps (count) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)⟩
  have x : s.regs.get? .x5 = some b := h.trailer
  have y : u.regs.get? .x5 = some b := ptr
  unfold historyWordsTrace event
  rw [buffer_entry e]
  simpa only [observe,reg,x,y,Option.getD_some,List.cons_append,List.nil_append,BitVec.add_zero,b,p]
    using rd.1.append (rd'.1.append plus.1)

end Quic.DetectLoss.Machine.RISCV64
