import Proofs.QuicShellNowARM64Arithmetic
import Proofs.QuicShellNowARM64Saved

namespace Quic.ShellNow.ARM64
open Quic.Baseline
open Quic.Winsock (plus reads)
open Quic.Winsock.ARM64 (observe words Executable reg Preserved ABI)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.Put24.Contract (Load)
open Arm64

set_option maxRecDepth 32000
set_option maxHeartbeats 4500000

variable {l : Load .windowsArm} {p : Key} {s t u : State} {es : List Event}


theorem values (e : Loaded l p s) {r : Reading} {x v : State}
    (first : Reply .counter p (counterEntry s) r.ticks x)
    (ready₁ : Native .counter p (counterEntry s))
    (reply : Reply .frequency p (frequencyEntry x) r.frequency v)
    (ready : Native .frequency p (frequencyEntry x)) :
    v.mem.read64 v.sp = r.ticks ∧
    v.mem.read64 (v.sp+8) = r.frequency := by
  have one := first.written
  have two := reply.written
  rw [ready₁.2.2.2.2.1] at one
  rw [ready.2.2.2.2.1] at two
  rw [reply.sp,ready.2.1]
  exact ⟨(ticksHeld e.geometry reply).trans one,two⟩

theorem compute (v : State) {r : Reading} (ok : Valid r)
    (x : v.mem.read64 v.sp = r.ticks) (y : v.mem.read64 (v.sp+8) = r.frequency) :
    reg (op23 (op22 (op21 (op20 (op19 (op18 (op17 (op16 (op15 (op14 v)))))))))) 11 = result r := by
  have pos : r.frequency ≠ 0 := by
    intro eq
    have p := ok.positive
    simp [eq] at p
  -- Reduce one register update at a time, with the input state abstract.
  have sum (a : State) : reg (op23 a) 11 = reg a 11 + reg a 12 := by rfl
  have finalDiv (a : State) : reg (op22 a) 12 =
      (if reg a 10 == 0 then 0 else reg a 12 / reg a 10) := by rfl
  have keep11 (a : State) : reg (op22 (op21 a)) 11 = reg a 11 := by rfl
  have scale12 (a : State) : reg (op21 a) 12 = reg a 12 * reg a 13 := by rfl
  have scale11 (a : State) : reg (op20 a) 11 = reg a 11 * reg a 13 := by rfl
  have keep12 (a : State) : reg (op20 a) 12 = reg a 12 := by rfl
  have keep13 (a : State) : reg (op20 a) 13 = reg a 13 := by rfl
  have million (a : State) : reg (op19 (op18 a)) 13 = 1000000 := by
    change (16960#64 &&& 0xffffffff0000ffff#64) ||| 983040#64 = 1000000#64
    decide
  have rem (a : State) : reg (op19 (op18 a)) 12 = reg a 12 := by rfl
  have sec (a : State) : reg (op19 (op18 (op17 a))) 11 = reg a 11 := by rfl
  have sub (a : State) : reg (op17 a) 12 = reg a 9 - reg a 11 * reg a 10 := by rfl
  have ticks : reg (op16 (op15 (op14 v))) 9 = r.ticks := x
  have freq : reg (op15 (op14 v)) 10 = r.frequency := y
  have freq16 (a : State) : reg (op16 a) 10 = reg a 10 := by rfl
  have freq21 (a : State) : reg (op21 (op20 (op19 (op18 (op17 a))))) 10 = reg a 10 := by rfl
  have quotient (a : State) : reg (op16 a) 11 =
      (if reg a 10 == 0 then 0 else reg a 9 / reg a 10) := by rfl
  have input : reg (op15 (op14 v)) 9 = r.ticks := x
  rw [sum, keep11, finalDiv, scale12, scale11, keep12, keep13, million, rem, sec,
    sub, ticks, freq21, freq16, quotient, input, freq]
  simp only [beq_iff_eq, if_neg pos]
  exact armDivide ok

end Quic.ShellNow.ARM64
