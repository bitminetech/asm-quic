import Proofs.QuicSendVNAlign
import Proofs.QuicSendVNARM64Copy
namespace Quic.SendVN.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

variable {before : View}

def saveLog (base sp : Address) (i : Nat) : List Event :=
  [⟨offset base (4*i),4,[(.write,sp+96,8)]⟩,⟨offset base (4*(i+1)),4,[]⟩,
    ⟨offset base (4*(i+2)),4,[(.write,sp+104,8)]⟩]

structure Saved (base : Address) (s t u : State) (off : Nat) (before : View) : Prop where
  atSite : At base s u off before
  src : reg u 1 = reg t 1
  dst : reg u 0 = reg t 0
  slot : reg u 22 = reg t 22
  body : reg u 24 = reg t 24
  count : u.mem.read64 (stack s+96) = reg t 2
  finish : u.mem.read64 (stack s+104) = reg t 0+reg t 2
  same : ∀ a, stackFree s a → u.mem.cells a = t.mem.cells a

theorem spillData (e : Entry os base s) (i : Nat) (lo : 96 ≤ i) (hi : i+8 ≤ 144) (v : Address)
    (ha : stackFree s a) : (m.write64 (offset (stack s) i) v).cells a = m.cells a := by
  apply write64_outside
  intro j hj eq
  rw [show offset (stack s) i + BitVec.ofNat 64 j = offset (stack s) (i+j) from plus _ _ _] at eq
  subst a
  exact slotBusy e (by omega) ha

theorem saveAt (e : Entry os base s) (h : At base s t (4*i) before)
    (site : i = 31 ∨ i = 66 ∨ i = 91) :
    ∃ u, Path base t (saveLog base (stack s) i) u ∧ Saved base s t u (4*(i+3)) before := by
  have al := stackAlign e h.sp
  have code := h.ready.stable.code e
  have write : t.mem.canWrite (t.sp+96) 8 = true := by
    rw [h.sp,Quic.MessageHash.ARM64.writable h.ready.stable.keep]
    exact e.writeStack 12 (by decide)
  have d0 : Arm64.decode words[i]! = some (.str .X64 (.gpr 2) (.Offset .sp 96)) := by
    rcases site with rfl|rfl|rfl
    · exact dec31
    · exact dec66
    · exact dec91
  have a := one (s:=t) (k:=i) code (by omega) h.pc h.live d0 (op31_eq _ _ al write)
  have m1 : (op31 t).mem = t.mem.write64 (stack s+96) (reg t 2) := by
    change t.mem.write64 (t.sp+96) (reg t 2) = _
    rw [h.sp]
  have r : Ready s (op31 t).mem before := by
    rw [m1];exact h.ready.spill e (i:=96) (by decide) (by decide) _
  have pc1 : (op31 t).pc = offset base (4*(i+1)) := by
    change t.pc+4 = _
    rw [h.pc,show 4*(i+1) = 4*i+4 by omega,← plus];rfl
  have d1 : Arm64.decode words[i+1]! = some (.addSubShift .W64 .ADD (.gpr 2) (.gpr 0) (.gpr 2) .LSL 0) := by
    rcases site with rfl|rfl|rfl
    · exact dec32
    · exact dec67
    · exact dec92
  have b := one (s:=op31 t) (k:=i+1) (r.stable.code e) (by omega) pc1 h.live d1 (op32_eq _ _)
  let v := op32 (op31 t)
  have pc2 : v.pc = offset base (4*(i+2)) := by
    change (op31 t).pc+4 = _
    rw [pc1,show 4*(i+2) = 4*(i+1)+4 by omega,← plus];rfl
  have d2 : Arm64.decode words[i+2]! = some (.str .X64 (.gpr 2) (.Offset .sp 104)) := by
    rcases site with rfl|rfl|rfl
    · exact dec33
    · exact dec68
    · exact dec93
  have write2 : v.mem.canWrite (v.sp+104) 8 = true := by
    change (op31 t).mem.canWrite (t.sp+104) 8 = true
    rw [h.sp,Quic.MessageHash.ARM64.writable r.stable.keep]
    exact e.writeStack 13 (by decide)
  have c := one (s:=v) (k:=i+2) (r.stable.code e) (by omega) pc2 h.live d2 (op33_eq _ _ al write2)
  have m2 : (op33 v).mem = (op31 t).mem.write64 (stack s+104) (reg t 0+reg t 2) := by
    change (op31 t).mem.write64 (t.sp+104) (reg t 0+reg t 2) = _
    rw [h.sp]
  have trace : Path base t (saveLog base (stack s) i) (op33 v) := by
    rw [← h.sp]
    rcases site with rfl|rfl|rfl <;> exact a.trans (b.trans c)
  refine ⟨op33 v,trace,⟨⟨?_,h.live,h.sp,h.header,h.size,h.event,h.scratch,h.node,?_⟩,
    rfl,rfl,rfl,rfl,?_,?_,?_⟩⟩
  · change v.pc+4 = _
    rw [pc2,show 4*(i+3) = 4*(i+2)+4 by omega,← plus];rfl
  · rw [m2];exact r.spill e (i:=104) (by decide) (by decide) _
  · rw [m2,m1,show stack s+104 = stack s+96+8 by bv_omega,following]
  · rw [m2,word_roundtrip]
  · intro q hq
    rw [m2,m1]
    exact (spillData e 104 (by decide) (by decide) _ hq).trans
      (spillData e 96 (by decide) (by decide) _ hq)

end Quic.SendVN.ARM64
