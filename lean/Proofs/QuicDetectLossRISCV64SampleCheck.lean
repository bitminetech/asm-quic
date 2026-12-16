import Proofs.QuicDetectLossFirstSample
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64PacketBits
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


variable {i off : Nat} {item : Expected.Slot}

variable {q : List HistoryEntry × Option SpanSweep}

def sampleCheckTrace (p : Buffers) (c : Address) :=
  [event p 336,event p 340 [(.read,c+2288,8)],event p 344]

theorem sampleCheck_run (e : Loaded l a) (valid : a.input.x.space ≤ 2)
    {pkt : Packet} (live : item.live = some pkt)
    (h : Tracking a s i item 336 q) (time : HasWord s 7 (packetTimeW a.input item)) :
    ∃ t, Steps (buffers a).entry (sampleCheckTrace (buffers a) (connection a)) s t ∧
      Tracking a t i item (if a.input.x.firstRTT.any (· < pkt.timeSent) = false then 424 else 348) q ∧
      HasWord t 7 (packetTimeW a.input item) := by
  let p := buffers a
  have f : Field p (connection a+2288) (a.input.c+2288) :=
    a.input.connField 2288 (by decide) (by decide)
  have same : View p (arena a s) (arena a s) := fun _ _ => rfl
  have value := Progress.firstSampleWord (a := a.input) h.progress valid
  have early := a.input.afterFirstSample valid h.atSlot live
  have pc : At (a := a) l s 336 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  have ad := one_addi (src := 9) (dst := 31) e pc (by decide) (by decide) (by decide)
    (connection a) h.connPtr 2047 rfl
  let u := regStep l.actualEntry 336 s 31 (connection a+2047)
  have cu : At (a := a) l u 340 := ad.2
  have scope : canRead p (connection a+2288) 8 := ⟨by decide,f.aligned e.geometry,.inl (f.area e.geometry)⟩
  have ptr : HasWord u 31 (connection a+2047) := word_set (by decide) _
  have rd := one_load8 (src := 31) (dst := 5) e cu (by decide) (by decide) (by decide)
    (connection a+2047) ptr 241 rfl (connection a+2288) (by rw [BitVec.add_assoc];rfl) scope
  have val : mappedBytes (mapping a u) (connection a+2288) 8 = firstW a.input :=
    (prior_word (s := u) same e f).trans value
  dsimp only at rd
  rw [val] at rd
  let v := regStep l.actualEntry 340 u 5 (firstW a.input)
  have cv : At (a := a) l v 344 := rd.2
  have br := one_branch (lhs := 5) (rhs := 7) (target := 424) e cv (by decide)
    .ge 80 (firstW a.input) (packetTimeW a.input item) (by decide) (by decide)
    (word_set (by decide) _) (regStep_keeps (regStep_keeps (time) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) rfl (pc_relative _ _ rfl) (by decide)
  dsimp only at br
  simp only [ge_test,decide_eq_true_eq,early] at br
  have x : u.regs.get? .x31 = some (connection a+2047) := ptr
  unfold sampleCheckTrace event
  rw [buffer_entry e]
  by_cases test : a.input.x.firstRTT.any (· < pkt.timeSent) = false
  · rw [if_pos test,if_pos test] at br
    rw [if_pos test]
    refine ⟨_,?_,
      ⟨⟨jump_keeps (regStep_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),br.2.frame,h.saved,h.writes⟩,by rw [buffer_entry e];exact br.2.pc,h.atSlot,h.progress,
    jump_keeps (regStep_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (regStep_keeps (h.index) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    h.scratch.regStep.regStep.jumpStep,
    jump_keeps (regStep_keeps (regStep_keeps (h.ptr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (regStep_keeps (h.number) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (regStep_keeps (h.delay) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (regStep_keeps (h.cutoff) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (regStep_keeps (h.latest) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (regStep_keeps (h.cursor) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    h.first,
    h.last,
    h.span,
    h.history,
    h.remaining,
    jump_keeps (regStep_keeps (regStep_keeps (h.record) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)⟩,
      jump_keeps (regStep_keeps (regStep_keeps (time) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)⟩
    simpa only [observe,reg,x,Option.getD_some,BitVec.add_assoc,List.cons_append,List.nil_append,
      show (2047 : Address) + 241 = 2288 by decide] using ad.1.append (rd.1.append br.1)
  · rw [if_neg test,if_neg test] at br
    rw [if_neg test]
    refine ⟨_,?_,
      ⟨⟨skip_keeps (regStep_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),br.2.frame,h.saved,h.writes⟩,by rw [buffer_entry e];exact br.2.pc,h.atSlot,h.progress,
    skip_keeps (regStep_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    skip_keeps (regStep_keeps (regStep_keeps (h.index) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    skip_keeps (regStep_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    h.scratch.regStep.regStep.skipStep,
    skip_keeps (regStep_keeps (regStep_keeps (h.ptr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    skip_keeps (regStep_keeps (regStep_keeps (h.number) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    skip_keeps (regStep_keeps (regStep_keeps (h.delay) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    skip_keeps (regStep_keeps (regStep_keeps (h.cutoff) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    skip_keeps (regStep_keeps (regStep_keeps (h.latest) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    skip_keeps (regStep_keeps (regStep_keeps (h.cursor) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    h.first,
    h.last,
    h.span,
    h.history,
    h.remaining,
    skip_keeps (regStep_keeps (regStep_keeps (h.record) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)⟩,
      skip_keeps (regStep_keeps (regStep_keeps (time) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)⟩
    simpa only [observe,reg,x,Option.getD_some,BitVec.add_assoc,List.cons_append,List.nil_append,
      show (2047 : Address) + 241 = 2288 by decide] using ad.1.append (rd.1.append br.1)

end Quic.DetectLoss.Machine.RISCV64
