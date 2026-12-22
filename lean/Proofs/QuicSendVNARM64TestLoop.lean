import Proofs.QuicSendVNARM64Moving
namespace Quic.SendVN.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}


variable {src : Address} {pc n : Nat} {xs : List UInt8}

def plain (base : Address) (pc : Nat) : Event := ⟨offset base (4*pc),4,[]⟩
def testWordLog (base : Address) (pc : Nat) := [plain base (pc+1),plain base (pc+2)]
def testByteLog (base : Address) (pc : Nat) := [plain base (pc+7)]

theorem testWord (e : Entry os base s) (site : pc = 76 ∨ pc = 101)
    (h : Moving base s t (pc+1) src k n i xs) (small : n ≤ 32) :
    ∃ u, Path base t (testWordLog base pc) u ∧
      Moving base s u (pc + if n-i < 8 then 7 else 3) src k n i xs := by
  have r := h.atSite
  have code := r.ready.stable.code e
  have p := one (s:=t) (k:=pc+1) code (by omega) r.pc r.live (at42 site) (op42_eq _ _)
  let v := op42 t
  have pc2 : v.pc = offset base (4*(pc+2)) := stepPC r.pc
  have q := one (s:=v) (k:=pc+2) code (by omega) pc2 r.live (at43 site) (op43_eq _ _)
  have branch : ConditionHolds .CC v.pstate = decide (n-i < 8) := by
    change ConditionHolds .CC (AddWithCarry64 (reg t 2) (~~~8#64) true).2 = _
    rw [compareCC,h.left,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  let out := {v with pc := offset base (4*(pc + if n-i < 8 then 7 else 3))}
  have next : op43 v = out := by
    unfold op43 out
    rw [branch,pc2]
    by_cases fit : n-i < 8
    · rw [decide_eq_true fit,if_pos fit,if_pos rfl,show 4*(pc+7) = 4*(pc+2)+20 by omega,← plus];rfl
    · rw [decide_eq_false fit,if_neg fit,if_neg (by decide),show 4*(pc+3) = 4*(pc+2)+4 by omega,← plus];rfl
  have path : Path base t (testWordLog base pc) (op43 v) := by
    rcases site with rfl|rfl <;> exact p.trans q
  rw [next] at path
  exact ⟨out,path,⟨rfl,r.live,r.sp,r.header,r.size,r.event,r.scratch,r.node,r.ready⟩,
    h.srcReg,h.dstReg,h.left,h.slot,h.part⟩

theorem testByte (e : Entry os base s) (site : pc = 76 ∨ pc = 101)
    (h : Moving base s t (pc+7) src k n i xs) (small : n ≤ 32) :
    ∃ u, Path base t (testByteLog base pc) u ∧
      Moving base s u (pc + if n-i = 0 then 12 else 8) src k n i xs := by
  have r := h.atSite
  have p := one (s:=t) (k:=pc+7) (r.ready.stable.code e) (by omega) r.pc r.live (at48 site) (op48_eq _ _)
  have zero : (reg t 2 == 0) = decide (n-i = 0) := by
    rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq,h.left,← BitVec.toNat_inj,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  let out := {t with pc := offset base (4*(pc + if n-i = 0 then 12 else 8))}
  have next : op48 t = out := by
    unfold op48 out
    rw [zero,r.pc]
    by_cases fit : n-i = 0
    · rw [decide_eq_true fit,if_pos fit,if_pos rfl,show 4*(pc+12) = 4*(pc+7)+20 by omega,← plus];rfl
    · rw [decide_eq_false fit,if_neg fit,if_neg (by decide),show 4*(pc+8) = 4*(pc+7)+4 by omega,← plus];rfl
  have path : Path base t (testByteLog base pc) (op48 t) := by
    rcases site with rfl|rfl <;> exact p
  rw [next] at path
  exact ⟨out,path,⟨rfl,r.live,r.sp,r.header,r.size,r.event,r.scratch,r.node,r.ready⟩,
    h.srcReg,h.dstReg,h.left,h.slot,h.part⟩

end Quic.SendVN.ARM64
