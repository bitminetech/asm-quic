import Proofs.QuicMessageHashARM64Loop
namespace Quic.MessageHash.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
variable {base delta a p : Address} {s t u : State}


theorem lengthBytes (m : Memory) (a : Address) :
    Matches (m.write64 (offset a 720) 36).read8 a 720 lengthWord := by
  intro i hi
  change i < 8 at hi
  rw [← addOffset]
  apply (Crypto.ARM64.Imported.write64_byte m _ 36 ⟨i,hi⟩).trans
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

structure Written (base : Address) (s u : State) : Prop where
  pc : u.pc = base+172
  live : u.status = .Running
  sp : u.sp = stack s
  stable : Stable s u.mem
  effect : Effect s.mem.read8 u.mem.read8 (tls s) (count s)

theorem committed (e : Entry base delta s) (h : At base s t 42 36)
    (v : reg t 9 = 36) : Written base s (op42 t) := by
  have mem : (op42 t).mem = t.mem.write64 (offset (tls s) 720) 36 := by
    change t.mem.write64 (tls t+720) (reg t 9) = _
    rw [h.bp,v];rfl
  have stable : Stable s (op42 t).mem := by
    rw [mem]
    exact h.stable.put _ (by decide) (by decide)
  refine ⟨h.nextPC,h.live,h.sp,stable,?_⟩
  rw [mem]
  obtain ⟨src,dst,_⟩ := finish h.out (wordFrame _ _ 36 720)
  refine ⟨src,lengthBytes _ _,dst,?_⟩
  rintro _ d o ⟨i,hi,rfl⟩
  have same := stable.away e _ (tlsFree e hi) d o
  rw [mem] at same
  simp only [Memory.read8,same]

def exitLog (base a : Address) : List Event :=
  [⟨base+120,4,[]⟩,⟨base+124,4,[]⟩,⟨base+144,4,[]⟩,
   ⟨base+164,4,[]⟩,⟨base+168,4,[(.write,a+720,8)]⟩]

theorem commitPath (e : Entry base delta s) (h : Ready base s t 4) :
    ∃ u, Path base t (exitLog base (tls s)) u ∧ Written base s u := by
  have p30 := h.run e (by decide) dec30 (op30_eq _ _)
  let v31 := op30 t
  have h31 : At base s v31 31 36 := ⟨h.nextPC,h.live,h.sp,h.bp,h.stable,h.out⟩
  have p31 := h31.run e (by decide) dec31 (op31_eq _ _)
  have taken : ConditionHolds .CC v31.pstate = true := by
    change ConditionHolds .CC (AddWithCarry64 (reg t 2) (~~~8#64) true).2 = true
    rw [h.count]
    decide +kernel
  rw [op31,if_pos taken] at p31
  let v36 := {v31 with pc := v31.pc+20}
  have pc36 : v36.pc = offset base (4*36) := by
    change v31.pc+20 = _
    rw [h31.pc]
    exact addOffset base 124 20
  have h36 : At base s v36 36 36 := ⟨pc36,h.live,h.sp,h.bp,h.stable,h.out⟩
  have p36 := h36.run e (by decide) dec36 (op36_eq _ _)
  have zero : (reg v36 2 == 0#64) = true := beq_iff_eq.mpr h.count
  rw [op36,if_pos zero] at p36
  let v41 := {v36 with pc := v36.pc+20}
  have pc41 : v41.pc = offset base (4*41) := by
    change v36.pc+20 = _
    rw [h36.pc]
    exact addOffset base 144 20
  have h41 : At base s v41 41 36 := ⟨pc41,h.live,h.sp,h.bp,h.stable,h.out⟩
  have p41 := h41.run e (by decide) dec41 (op41_eq _ _)
  let v42 := op41 v41
  have h42 : At base s v42 42 36 := ⟨h41.nextPC,h.live,h.sp,h.bp,h.stable,h.out⟩
  have grant : v42.mem.canWrite (reg v42 20+720) 8 = true := by
    change v42.mem.canWrite (tls v42+720) 8 = true
    rw [h42.bp]
    exact h.stable.write e.writeLength
  have p42 := h42.run e (by decide) dec42 (op42_eq _ _ grant)
  change Path base v42 [⟨base+168,4,[(.write,tls v42+720,8)]⟩] (op42 v42) at p42
  rw [h42.bp] at p42
  exact ⟨_,p30.trans (p31.trans (p36.trans (p41.trans p42))),committed e h42 rfl⟩

#print axioms commitPath
end Quic.MessageHash.ARM64
