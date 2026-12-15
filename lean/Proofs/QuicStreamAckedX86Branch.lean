import Proofs.QuicStreamAckedX86MarkResult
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


def Located (a : Invocation os) (s : Cpu) (i : Nat) :=
  s.rip = addr (buffers a).entry i

structure Working (a : Invocation os) (s : Cpu) (r : Interval) : Prop extends Control a s where
  ptr : s.regs.rbp = streamPtr a
  start : s.regs.r12 = r.start
  stop : s.regs.r13 = r.stop
  list : s.regs.rbx = streamPtr a + 200

structure Branch (a : Invocation os) (s : Cpu) : Prop extends Working a s (input a).incoming where
  pc : Located a s (if (input a).fin = 0 then 69 else 61)
  view : View (buffers a) (arena a s) (arena a a.initial)


theorem Tested.view (h : Tested a s) (g : Geometry os.profile (buffers a)) :
    View (buffers a) (arena a s) (arena a a.initial) :=
  keep_state h.stackOnly g.stateValid fun _ st sp => g.stateApart _ st (stack_in sp)

open Quic.HeapFree.X86_64 (cmp)

theorem countFlag (s : Cpu) (v : Address) :
    (cmp s .b (s.mem.readSize .b v) 0).flags.zf = decide ((s.mem.read v).toNat = 0) := by
  simp [cmp,Flags.sub,Flags.fromResult,Value.isZero,Flags.subResult,Value.trunc,Size.mask,
    Mem.readSize,Mem.readN,Size.bytes]
  <;> apply Bool.eq_iff_iff.mpr
  <;> simp only [beq_iff_eq,decide_eq_true_eq,BitVec.and_assoc,BitVec.and_self]
  rw [BitVec.toNat_eq,BitVec.toNat_and,BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
  change ((s.mem.read v).toNat &&& (2^8-1) = 0) ↔ _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (s.mem.read v).isLt]


def branchTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 48,7,[]⟩,⟨addr p.entry 55,4,[(.read,p.request + 24,1)]⟩,⟨addr p.entry 59,2,[]⟩]

theorem branch_run (e : Loaded l a) (targets : Targets (buffers a)) (h : Tested a s)
    (live : skipped a = false) :
    ∃ t, Steps (buffers a).entry (branchTrace (buffers a)) s t ∧ Branch a t := by
  let p := buffers a
  have pc : s.rip = addr p.entry 48 := by simpa only [live,Bool.false_eq_true,if_false] using h.pc
  let u := scalar p.entry s 48
  let v := scalar p.entry u 55
  let t := scalar p.entry v 59
  have fetch := h.image e
  have code := canonical_code e
  have path := scalarStep (s := s) 48 (by decide) fetch pc h.running code
    targets.add targets.advance targets.lost (by intro h; contradiction)
    (scalarStep (s := u) 55 (by decide) fetch rfl h.running code
      targets.add targets.advance targets.lost (by intro h; contradiction)
      (scalarStep (s := v) 59 (by decide) fetch rfl h.running code
        targets.add targets.advance targets.lost (by intro h; contradiction) (.stop t)))
  have arg : u.regs.rsi = p.request := h.arg
  have low : (s.mem.read (p.request + 24)).toNat = (input a).fin.toNat := by
    have word : s.mem.readSize .q (p.request + 24) = (input a).fin :=
      (request_words e h.stackOnly).r24
    have pick := read_digit s.mem (p.request + 24) 0 (by decide)
    rw [word] at pick
    have f : (input a).fin = 0 ∨ (input a).fin = 1 := a.input.valid.2.1
    simpa only [BitVec.ofNat_eq_ofNat,BitVec.add_zero] using
      (show (s.mem.read (p.request + 24 + BitVec.ofNat 64 0)).toNat = (input a).fin.toNat by
        rw [← pick]; rcases f with h|h <;> rw [h] <;> rfl)
  have zf : v.flags.zf = decide ((input a).fin = 0) := by
    change (cmp s .b (s.mem.readSize .b (s.regs.rsi + 24)) 0).flags.zf = _
    rw [countFlag,h.arg,low]
    have f : (input a).fin = 0 ∨ (input a).fin = 1 := a.input.valid.2.1
    rcases f with f|f <;> rw [f] <;> rfl
  refine ⟨t,?_,⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,h.ptr,h.start,h.stop,?_⟩,?_,h.view e.geometry⟩
  · simpa only [observe,branchTrace,arg] using path
  · change s.regs.rbp + 200 = _
    rw [h.ptr]
  · change addr p.entry (if v.flags.zf then 69 else 61) = _
    simp only [Located,zf,decide_eq_true_eq,p]

end Quic.StreamAcked.X86_64
