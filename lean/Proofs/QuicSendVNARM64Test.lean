import Proofs.QuicSendVNARM64Save
namespace Quic.SendVN.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

variable {before : View}

def testLog (base : Address) (i : Nat) : List Event :=
  [⟨offset base (4*i),4,[]⟩,⟨offset base (4*(i+1)),4,[]⟩,⟨offset base (4*(i+2)),4,[]⟩]

structure Tested (base : Address) (s t u : State) (off : Nat) (before : View) : Prop where
  atSite : At base s u off before
  src : reg u 1 = reg t 1
  dst : reg u 0 = reg t 0
  slot : reg u 22 = reg t 22
  body : reg u 24 = reg t 24
  same : u.mem = t.mem

theorem branchAt (e : Entry os base s) (h : At base s t (4*i) before)
    (site : i = 34 ∨ i = 69 ∨ i = 94) (q : Bool)
    (mode : q = decide (alignedPair (reg t 0) (reg t 1))) :
    ∃ u, Path base t (testLog base i) u ∧
      Tested base s t u (4*(i+2)+(if q then 4 else 20)) before := by
  have code := h.ready.stable.code e
  have d0 : Arm64.decode words[i]! = some (.logicalShift .W64 .ORR (.gpr 2) (.gpr 0) (.gpr 1) .LSL 0) := by
    rcases site with rfl|rfl|rfl
    · exact dec34
    · exact dec69
    · exact dec94
  have d1 : Arm64.decode words[i+1]! = some (.logicalImm .W64 .ANDS .xzr (.gpr 2) 7) := by
    rcases site with rfl|rfl|rfl
    · exact dec35
    · exact dec70
    · exact dec95
  have d2 : Arm64.decode words[i+2]! = some (.bCond .NE 20) := by
    rcases site with rfl|rfl|rfl
    · exact dec36
    · exact dec71
    · exact dec96
  have a := one (s:=t) (k:=i) code (by omega) h.pc h.live d0 (op34_eq _ _)
  have pc1 : (op34 t).pc = offset base (4*(i+1)) := by
    change t.pc+4 = _
    rw [h.pc,show 4*(i+1) = 4*i+4 by omega,← plus];rfl
  have b := one (s:=op34 t) (k:=i+1) code (by omega) pc1 h.live d1 (op35_eq _ _)
  let v := op35 (op34 t)
  have pc2 : v.pc = offset base (4*(i+2)) := by
    change (op34 t).pc+4 = _
    rw [pc1,show 4*(i+2) = 4*(i+1)+4 by omega,← plus];rfl
  have c := one (s:=v) (k:=i+2) code (by omega) pc2 h.live d2 (op36_eq _ _)
  have path : Path base t (testLog base i) (op36 v) := by
    rcases site with rfl|rfl|rfl <;> exact a.trans (b.trans c)
  have mask : ((reg t 0 ||| reg t 1) &&& 7#64 == 0) = q := by
    rw [mode,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]
    exact pairZero _ _
  have cond : ConditionHolds .NE v.pstate = !q := congrArg (!·) mask
  let out := {v with pc := offset base (4*(i+2)+(if q then 4 else 20))}
  have step : op36 v = out := by
    unfold out op36
    rw [cond,pc2,← plus]
    cases q <;> rfl
  rw [step] at path
  exact ⟨out,path,⟨⟨rfl,h.live,h.sp,h.header,h.size,h.event,h.scratch,h.node,h.ready⟩,
    rfl,rfl,rfl,rfl,rfl⟩⟩

end Quic.SendVN.ARM64
