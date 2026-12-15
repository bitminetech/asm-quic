import Proofs.QuicStreamAckedX86Control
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

def flags (a : Invocation os) := readWord (arena a a.initial) ((input a).stream + 48)
def skipped (a : Invocation os) := reset (arena a a.initial) (input a).stream

structure Tested (a : Invocation os) (s : Cpu) : Prop extends Control a s where
  pc : s.rip = addr (buffers a).entry (if skipped a then 210 else 48)
  ptr : s.regs.rbp = streamPtr a
  start : s.regs.r12 = (input a).start
  stop : s.regs.r13 = (input a).incoming.stop
  arg : s.regs.rsi = (buffers a).request

  stackOnly : MemoryFrame ((buffers a).stackWrite os.profile).Contains a.initial.mem s.mem

private theorem readN_bit (m : Mem) (a : Address) (n byte i : Nat)
    (within : byte < n) (bit : i < 8) (word : 8 * byte + i < 64) :
    (m.readN a n).getLsbD (8 * byte + i) = (m.read (a + BitVec.ofNat 64 byte)).getLsbD i := by
  induction n generalizing a byte with
  | zero => omega
  | succ n ih =>
    rw [Mem.readN, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    cases byte with
    | zero => simp [bit, show i < 64 by omega]
    | succ byte =>
      have ge : ¬8 * (byte + 1) + i < 8 := by omega
      have sub : 8 * (byte + 1) + i - 8 = 8 * byte + i := by omega
      simp only [word, decide_true, ge, decide_false, Bool.not_false, Bool.true_and, sub,
        BitVec.getLsbD_of_ge (m.read a) _ (by omega : 8 ≤ 8 * (byte + 1) + i), Bool.or_false]
      rw [ih _ _ (by omega) (by omega), BitVec.add_assoc, show (1 : Address) = BitVec.ofNat 64 1 from rfl,
        ← BitVec.ofNat_add, Nat.add_comm 1 byte]

theorem reset_bit (m : Mem) (p : Address) :
    (m.readSize .q (p + 48)).getLsbD 11 = (m.read (p+49)).getLsbD 3 := by
  have a := readN_bit m (p+48) 8 1 3 (by decide) (by decide) (by decide)
  rw [show p + 48 + BitVec.ofNat 64 1 = p+49 by bv_omega] at a
  exact a

theorem byte_test (s : Cpu) (b : BitVec 8) :
    (Quic.HeapFree.X86_64.logic s .b ((b.setWidth 64) &&& 8)).flags.zf = !b.getLsbD 3 := by
  have all : ∀ b : BitVec 8,
      ((((b.setWidth 64) &&& 8) &&& 255) == 0) = !b.getLsbD 3 := by decide +kernel
  simpa [Quic.HeapFree.X86_64.logic, Flags.logic, Flags.fromResult, Value.isZero,
    Value.trunc, Size.mask, BitVec.and_assoc] using all b

def testTrace (p : Buffers) (stream : Nat) : List Event :=
  [⟨addr p.entry 38,4,[(.read,ptr p stream + 49,1)]⟩,⟨addr p.entry 42,6,[]⟩]

theorem test_run (e : Loaded l a) (targets : Targets (buffers a)) (h : Fields a s) :
    ∃ t, Steps (buffers a).entry (testTrace (buffers a) (input a).stream) s t ∧ Tested a t := by
  let p := buffers a
  let z := scalar p.entry s 38
  let t := scalar p.entry z 42
  have image := h.control.image e
  have code := canonical_code e
  have path := scalarStep (s := s) 38 (by decide) image h.pc h.running code
    targets.add targets.advance targets.lost (by intro h; contradiction)
    (scalarStep (s := z) 42 (by decide) image rfl h.running code
      targets.add targets.advance targets.lost (by intro h; contradiction) (.stop t))
  have f : s.mem.readSize .q (streamPtr a + 48) = flags a :=
    field_word e (h.view e.geometry) 48 (by decide)
  have zf : z.flags.zf = !skipped a := by
    change (Quic.HeapFree.X86_64.logic s .b
      ((s.mem.readSize .b (s.regs.rbp + 49)) &&& 8)).flags.zf = !(flags a).getLsbD 11
    rw [h.ptr,← f,reset_bit]
    have read (d : Address) : s.mem.readSize .b d = (s.mem.read d).setWidth 64 := by
      simp [Mem.readSize,Mem.readN,Size.bytes]
    rw [read,byte_test]
  refine ⟨t,?_,⟨h.running,h.sp,h.fixed,h.saved,h.control.writes⟩,?_,h.ptr,h.start,h.stop,h.arg,h.writes⟩
  · simpa only [testTrace,observe,h.ptr] using path
  · change addr p.entry (if !z.flags.zf then 210 else 48) = _
    rw [zf,Bool.not_not]

end Quic.StreamAcked.X86_64
