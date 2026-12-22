import Proofs.QuicMaybeKeyUpdateRISCV64Config

noncomputable section
namespace Quic.MaybeKeyUpdate.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.MaybeKeyUpdate.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (within atByte inside)
open Quic.KeyUpdate (writable Outside Framed Covers)
open Quic.NextRxKeys.RISCV64 (wordRead)
variable {i j k n off : Nat} {v x y : RAMMachine} {z w : Address}

def saveLog (base sp : Address) := [quiet base 0] ++ (List.range 13).map (spillEvent base sp)

def decisionLog (base sp conn st : Address) (g : Gate) : List Event :=
  saveLog base sp ++
  (log28 base conn ++
  (if g.state = 2 then
  (log38 base conn ++
  (if g.flags &&& 8 ≠ 0 then
  (log50 base conn ++
  (if g.previousUntil = -1 then
  (configLog base st g ++
  (log76 base conn ++
  (if (threshold g.configured).toNat ≤ g.sent.toNat then
  (log84 base conn ++
  (if g.largest ≠ -1 then
  (log94 base conn) else [])) else []))) else [])) else [])) else []))

def pathLog (p : Placement) (base : Address) (s : RAMMachine) :=
  decisionLog base (stack s) (conn s) (statePtr s) (control p s)

theorem decision (e : Entry p base s perm) :
    ∃ u, Path base s (pathLog p base s) u ∧ Ready p base s u ∧
      At p base s u (if due (control p s) then 102 else 116) := by
  obtain ⟨v0,p0,h⟩ := pushAll e (Nat.le_refl 13)
  have r0 := start h
  have b0 := h.pos
  unfold pathLog decisionLog
  obtain ⟨v28,p28,r28,b28⟩ := guard28 e r0 b0
  by_cases h28 : (control p s).state = 2
  case neg =>
    have skip : ¬due (control p s) := fun h => h28 h.1
    rw [if_neg h28] at b28
    rw [if_neg skip,if_neg h28,List.append_nil]
    exact ⟨v28,(p0.trans p28),r28,b28⟩
  rw [if_pos h28] at b28
  rw [if_pos h28]
  obtain ⟨v38,p38,r38,b38⟩ := guard38 e r28 b28
  by_cases h38 : (control p s).flags &&& 8 ≠ 0
  case neg =>
    have skip : ¬due (control p s) := fun h => h38 h.2.1
    rw [if_neg h38] at b38
    rw [if_neg skip,if_neg h38,List.append_nil]
    exact ⟨v38,(p0.trans (p28.trans p38)),r38,b38⟩
  rw [if_pos h38] at b38
  rw [if_pos h38]
  obtain ⟨v50,p50,r50,b50⟩ := guard50 e r38 b38
  by_cases h50 : (control p s).previousUntil = -1
  case neg =>
    have skip : ¬due (control p s) := fun h => h50 h.2.2.1
    rw [if_neg h50] at b50
    rw [if_neg skip,if_neg h50,List.append_nil]
    exact ⟨v50,(p0.trans (p28.trans (p38.trans p50))),r50,b50⟩
  rw [if_pos h50] at b50
  rw [if_pos h50]
  obtain ⟨v60,p60,r60,b60,arg60⟩ := configStep e r50 b50
  obtain ⟨v76,p76,r76,b76⟩ := guard76 e r60 b60 arg60
  by_cases h76 : (threshold (control p s).configured).toNat ≤ (control p s).sent.toNat
  case neg =>
    have skip : ¬due (control p s) := fun h => h76 h.2.2.2.1
    rw [if_neg h76] at b76
    rw [if_neg skip,if_neg h76,List.append_nil]
    exact ⟨v76,(p0.trans (p28.trans (p38.trans (p50.trans (p60.trans p76))))),r76,b76⟩
  rw [if_pos h76] at b76
  rw [if_pos h76]
  obtain ⟨v84,p84,r84,b84,arg84⟩ := guard84 e r76 b76
  by_cases h84 : (control p s).largest ≠ -1
  case neg =>
    have skip : ¬due (control p s) := fun h => h84 h.2.2.2.2.1
    rw [if_neg h84] at b84
    rw [if_neg skip,if_neg h84,List.append_nil]
    exact ⟨v84,(p0.trans (p28.trans (p38.trans (p50.trans (p60.trans (p76.trans p84)))))),r84,b84⟩
  rw [if_pos h84] at b84
  rw [if_pos h84]
  obtain ⟨v94,p94,r94,b94⟩ := guard94 e r84 b84 arg84
  by_cases h94 : (control p s).first.toNat ≤ (control p s).largest.toNat
  case neg =>
    have skip : ¬due (control p s) := fun h => h94 h.2.2.2.2.2
    rw [if_neg h94] at b94
    rw [if_neg skip]
    exact ⟨v94,(p0.trans (p28.trans (p38.trans (p50.trans (p60.trans (p76.trans (p84.trans p94))))))),r94,b94⟩
  rw [if_pos h94] at b94
  have yes : due (control p s) := ⟨h28,h38,h50,h76,h84,h94⟩
  rw [if_pos yes]
  exact ⟨v94,(p0.trans (p28.trans (p38.trans (p50.trans (p60.trans (p76.trans (p84.trans p94))))))),r94,b94⟩

theorem bound (p : Placement) (base : Address) (s : RAMMachine) : (pathLog p base s).length ≤ 34 := by
  unfold pathLog decisionLog configLog
  repeat' split
  all_goals simp [saveLog,log28,log38,log50,log76,log84,log94]

end Quic.MaybeKeyUpdate.RISCV64
