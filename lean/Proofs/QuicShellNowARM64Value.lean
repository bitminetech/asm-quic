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
  let t1 := op14 v
  let t2 := op15 t1
  let t3 := op16 t2
  let t4 := op17 t3
  let t5 := op18 t4
  let t6 := op19 t5
  let t7 := op20 t6
  let t8 := op21 t7
  let t9 := op22 t8
  let sec := r.ticks / r.frequency
  let rest := r.ticks - sec * r.frequency
  have seconds : reg t3 11 = sec := by
    change (if v.mem.read64 (v.sp+8) == 0 then 0 else v.mem.read64 v.sp / v.mem.read64 (v.sp+8)) = _
    rw [x,y];simp only [beq_iff_eq,if_neg pos];rfl
  have remain : reg t4 12 = rest := by
    change v.mem.read64 v.sp - reg t3 11 * v.mem.read64 (v.sp+8) = _
    rw [seconds,x,y]
  have million : reg t6 13 = 1000000 := by
    change (16960#64 &&& 0xffffffff0000ffff#64) ||| 983040#64 = 1000000#64
    decide
  have first : reg t7 11 = sec * 1000000 := by
    change reg t3 11 * reg t6 13 = _
    rw [seconds,million]
  have scaled : reg t8 12 = rest * 1000000 := by
    change reg t4 12 * reg t6 13 = _
    rw [remain,million]
  have last : reg t9 12 = (rest * 1000000) / r.frequency := by
    change (if v.mem.read64 (v.sp+8) == 0 then 0 else reg t8 12 / v.mem.read64 (v.sp+8)) = _
    rw [scaled,y];simp only [beq_iff_eq,if_neg pos]
  change reg t7 11 + reg t9 12 = _
  rw [first,last]
  exact armDivide ok

end Quic.ShellNow.ARM64
