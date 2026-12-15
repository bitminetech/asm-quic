import Proofs.QuicVgetX86_64
import Proofs.QuicCheckEventX86_64State

namespace Quic.CheckEvent.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : Cpu} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.X86_64 (MemoryFrame)
open Quic.Lookup.X86_64 (header)


set_option linter.unusedSimpArgs false

open Quic.Vget.X86_64 (carry allOnes)

def set (s : Cpu) (r : GPR) (v pc : Address) :=
  {s with regs := s.regs.set r v, rip := pc}

theorem Live.setReg (h : Live c s) (r : GPR) (ok : r = .rcx ∨ r = .r8 ∨ r = .rax)
    (v pc : Address) : Live c (set s r v pc) := by
  have keep (q : GPR) (safe : HeapAlloc.X86_64.preserved q) :
      (set s r v pc).regs.get q = s.regs.get q := by
    rcases safe with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ok with rfl|rfl|rfl <;> rfl
  rcases ok with rfl|rfl|rfl <;>
    exact ⟨h.kept,h.running,h.sp,h.amb,fun q w => (keep q w).trans (h.saved q w),h.direction,
      h.event,h.room,h.output⟩

def tested (s : Cpu) (x y pc : Address) := {s with flags := Flags.sub .q x y s.flags,rip := pc}

theorem Live.checkedAt (h : Live c s) (x y pc : Address) : Live c (tested s x y pc) :=
  ⟨h.kept,h.running,h.sp,h.amb,h.saved,h.direction,h.event,h.room,h.output⟩

theorem canonicalCode (c : Call os) {i : Nat} (hi : i < 246) :
    canonical (atByte c.d.a.entry i) = true :=
  c.canon (c.d.a.code os.profile) (by simp) _
    (member (i := i) (c.d.text _ (by simp)).1 (by rw [codeWidth];exact hi))

theorem zeroFlag (a b : Val) (f : Flags) :
    (Flags.sub .q a b f).zf = (a == b) := by
  simp [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc, Size.mask,
    show ∀ x : Val, x &&& 0xffffffffffffffff#64 = x from fun _ => BitVec.and_allOnes]
  have zero : a - b = 0#64 ↔ a = b := by
    rw [BitVec.toNat_eq (x := a-b), BitVec.toNat_eq (x := a), BitVec.toNat_sub]
    change (2^64 - b.toNat + a.toNat) % 2^64 = 0 ↔ a.toNat = b.toNat
    have ha := a.isLt
    have hb := b.isLt
    omega
  apply Bool.eq_iff_iff.mpr
  simpa using zero

theorem roomValue (h : Live c s) : s.mem.readSize .q c.d.a.room = num c.d.a.count := by
  exact (h.kept.readN _ 8 (fun j hj => inputKept c.d (r := c.d.a.header)
    (by simp) _ (member c.d.room (i := j) hj))).trans c.loaded.room

theorem fieldValue (h : Live c s) {i : Nat} (fits : i+8 ≤ c.d.a.count) :
    s.mem.readSize .q (atByte c.d.a.event i) = field c i := by
  unfold field fields bounded
  rw [if_pos (show i + 8 ≤ (args (model os) c).count from fits)]
  exact h.kept.readN _ 8 (fun j hj => fieldCell c.d fits hj)

end Quic.CheckEvent.X86_64
