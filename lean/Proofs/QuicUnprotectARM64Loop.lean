import Proofs.QuicUnprotectARM64Chunk

namespace Quic.Unprotect.ARM64
open Quic.HkdfExtract (atByte within plus Stack Delta inside)
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}


def loopLog (base : Address) (s : State) : List Event :=
  [⟨base+124,4,[(.read,spot s 1712,8)]⟩] ++ (chunkLog base s 0 ++ (chunkLog base s 8 ++
  [⟨base+128,4,[]⟩,⟨base+132,4,[]⟩,⟨base+152,4,[]⟩]))

theorem finishLoop (e : Entry os base s) (fit : (pointers s).fits) (f : Local s m)
    (h : Moving base s t m 16) :
    ∃ u, Path (win os) base t [⟨base+128,4,[]⟩,⟨base+132,4,[]⟩,⟨base+152,4,[]⟩] u ∧
      u.pc = base+172 ∧ Sampled s u := by
  let v32 := t
  have c32 := h.pc
  have code := h.stable.code e
  have p32 := one (s:=v32) (k:=32) code (by decide) c32 h.live (dec32 (win os)) (op32_eq _ _)
  let v33 := op32 v32
  have c33 : v33.pc = base+132 := by
    change v32.pc+4 = _
    rw [c32,BitVec.add_assoc];rfl
  have p33 := one (s:=v33) (k:=33) code (by decide) c33 h.live (dec33 (win os)) (op33_eq _ _)
  have zero : reg t 2 = 0 := h.count
  have endTest : ConditionHolds .CC v33.pstate = true := by
    change ConditionHolds .CC (AddWithCarry64 (reg t 2) (~~~8) true).2 = _
    rw [compareCC,zero];decide
  rw [op33,endTest,if_pos rfl] at p33
  let v38 := {v33 with pc := v33.pc+20}
  have c38 : v38.pc = base+152 := by
    change v33.pc+20 = _
    rw [c33,BitVec.add_assoc];rfl
  have p38 := one (s:=v38) (k:=38) code (by decide) c38 h.live (dec38 (win os)) (op38_eq _ _)
  have last : reg v38 2 = 0 := zero
  simp only [op38,last,beq_self_eq_true,if_true,c38,BitVec.add_assoc] at p38
  exact ⟨_,p32.trans (p33.trans p38),rfl,h.live,h.sp,h.key,h.buf,h.pn,h.work,h.stable,
    e.buffers.transfer fit (fun _ off => f.same e off) h.data⟩

theorem loopPath (e : Entry os base s) (fit : (pointers s).fits) (h : Held s t)
    (pc : t.pc = base+124) :
    ∃ u, Path (win os) base t (loopLog base s) u ∧ u.pc = base+172 ∧ Sampled s u := by
  have a := arg96 h.sp
  have perm : t.mem.canRead (t.sp+96) 8 = true := by
    rw [a];exact h.fixed.stable.keep.readable _ _ (e.stackRead 1712 8 (by decide))
  have p := one (s:=t) (k:=31) (h.fixed.code e) (by decide) pc h.live (dec31 (win os))
    (op31_eq _ _ (stackAlign e h.sp) perm)
  change Path _ _ _ [⟨base+124,4,[(.read,t.sp+96,8)]⟩] _ at p
  rw [a] at p
  have start : Moving base s (op31 t) t.mem 0 := by
    refine ⟨?_,h.live,h.sp,h.key,h.buf,h.pn,h.work,h.fixed.stable,?_,?_,?_,Quic.Copy.copied_zero _ _ _⟩
    · change t.pc+4 = _
      rw [pc,BitVec.add_assoc];rfl
    · exact h.dst.trans (BitVec.add_zero _).symm
    · exact h.src.trans (BitVec.add_zero _).symm
    · change t.mem.read64 (t.sp+96) = _
      rw [a];exact h.count
  obtain ⟨u,p1,f1⟩ := chunk e fit start (by decide)
  obtain ⟨v,p2,f2⟩ := chunk e fit f1 (by decide)
  obtain ⟨w,p3,f3⟩ := finishLoop e fit h.fixed f2
  exact ⟨w,p.trans (p1.trans (p2.trans p3)),f3⟩

#print axioms loopPath
end Quic.Unprotect.ARM64
