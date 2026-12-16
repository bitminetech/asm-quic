import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostRISCV64Baseline
import Expected.QuicDetectLossRISCV64CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64Triple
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


variable {d : Children l} {off : Nat}

private theorem cc_fields {u v w x y z : Address} (a : u = x) (b : v = y) (c : w = z) :
    CCLost.CongestionState.mk u v w = CCLost.CongestionState.mk x y z := by rw [a,b,c]

theorem CCStart.values (h : CCStart a s) (e : Loaded l a)
    {c : CCLost.RISCV64.Context} (call : c.p = ccValues a s) (map : c.map = mapping a s) :
    CCLost.RISCV64.before c = congestion (arena a s) a.input.c ∧
    CCLost.RISCV64.sentWord c = lossWord a.input.x := by
  have view : View (buffers a) (arena a s) (arena a s) := fun _ _ => rfl
  have old : CCLost.RISCV64.before c = congestion (arena a s) a.input.c := by
    rw [CCLost.RISCV64.before,map,call]
    exact cc_fields
      (prior_word (s := s) view e (a.input.connField 2248 (by decide) (by decide)))
      (prior_word (s := s) view e (a.input.connField 2232 (by decide) (by decide)))
      (prior_word (s := s) view e (a.input.connField 2240 (by decide) (by decide)))
  have send : CCLost.RISCV64.sentWord c = lossWord a.input.x := by
    rw [CCLost.RISCV64.sentWord,map,call]
    have fit : (slot (buffers a) 112).toNat+8 ≤ 2^64 :=
      (e.geometry.stackArgArea e.stackAligned _ (.inl rfl)).2.2
    exact (mappedWord (a := a) (s := s) fit rfl).trans h.word
  exact ⟨old,send⟩

theorem CCStart.memory (h : CCStart a s) (e : Loaded l a) (valid : a.input.x.space ≤ 2)
    {c : CCLost.RISCV64.Context} (call : c.p = ccValues a s) (map : c.map = mapping a s)
    (phys : c.physical = fun off => a.physical (connection a + off))
    (mem : t.mem = CCLost.RISCV64.referenceMemory c) :
    RetainsRAM s t ∧ (∀ b, a.footprint b → s.mem[b]? = t.mem[b]?) ∧
    MemoryFrame (buffers a).ram.Contains (bytes a s) (bytes a t) ∧
    View (buffers a) (arena a t) (ccResult (arena a s) a.input.c a.input.x) := by
  have view : View (buffers a) (arena a s) (arena a s) := fun _ _ => rfl
  obtain ⟨old,send⟩ := h.values e call map
  have now : CCLost.RISCV64.nowWord c = clockW a.input.x := by
    rw [CCLost.RISCV64.nowWord,map,call]
    exact (prior_word (s := s) view e a.input.nowField).trans
      (Progress.endTime (a := a.input) h.progress valid)
  unfold CCLost.RISCV64.referenceMemory at mem
  dsimp only at mem
  rw [old,send,now,call,phys] at mem
  unfold ccResult
  dsimp only
  split
  · rename_i yes
    rw [if_pos yes] at mem
    exact threeWrites (s := s) (t := t) e
      (a.input.connField 2248 (by decide) (by decide)) (a.input.connField 2240 (by decide) (by decide)) (a.input.connField 2232 (by decide) (by decide))
      _ _ _ mem
  · rename_i no
    rw [if_neg no] at mem
    change t.mem = s.mem at mem
    have same := bytes_mem_congr (a := a) (s := t) (t := s) mem
    refine ⟨(by intro i hi; rw [mem]; exact hi),(fun b _ => by rw [mem]),?_,?_⟩
    · rw [same];exact fun _ _ => rfl
    · unfold arena;rw [same];exact fun _ _ => rfl

end Quic.DetectLoss.Machine.RISCV64
