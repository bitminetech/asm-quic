import Proofs.QuicMaybeKeyUpdateARM64Config
import Proofs.QuicMaybeKeyUpdateARM64Guard

namespace Quic.MaybeKeyUpdate.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset addOffset)
open Quic.HkdfExtract (within atByte inside)
open Quic.KeyUpdate (Outside Framed Covers writable)
open Quic.ExpandLabel.ARM64 (OS)
open Quic.TPWrite.ARM64.Access (Retained)
open Quic.NextRxKeys.ARM64 (wordRead)

set_option maxRecDepth 25000
set_option maxHeartbeats 2200000
variable {base delta a p : Address} {s t u v x y : State} {os : OS} {k : Nat}

def decisionLog (base sp conn st : Address) (g : Gate) : List Event :=
  prefixLog base sp ++
  (log7 base conn ++
  (if g.state = 2 then
  (log10 base conn ++
  (if g.flags &&& 8 ≠ 0 then
  (log13 base conn ++
  (if g.previousUntil = -1 then
  (configLog base st ++
  (log23 base conn ++
  (if (threshold g.configured).toNat ≤ g.sent.toNat then
  (log26 base conn ++
  (if g.largest ≠ -1 then
  (log29 base conn) else [])) else []))) else [])) else [])) else []))

def pathLog (base : Address) (s : State) := decisionLog base s.sp (reg s 19) (reg s 27) (control s)

theorem decision (e : Entry base s) :
    ∃ u, Path base s (pathLog base s) u ∧ Ready base s u (if due (control s) then 32 else 36) := by
  have p0 := prefixPath e
  have r0 := start e
  unfold pathLog decisionLog
  obtain ⟨v7,p7,r7⟩ := guard7 e r0
  by_cases h7 : (control s).state = 2
  case neg =>
    have skip : ¬due (control s) := fun h => h7 h.1
    rw [if_neg h7] at r7
    rw [if_neg skip,if_neg h7,List.append_nil]
    exact ⟨v7,(p0.trans p7),r7⟩
  rw [if_pos h7] at r7
  rw [if_pos h7]
  obtain ⟨v10,p10,r10⟩ := guard10 e r7
  by_cases h10 : (control s).flags &&& 8 ≠ 0
  case neg =>
    have skip : ¬due (control s) := fun h => h10 h.2.1
    rw [if_neg h10] at r10
    rw [if_neg skip,if_neg h10,List.append_nil]
    exact ⟨v10,(p0.trans (p7.trans p10)),r10⟩
  rw [if_pos h10] at r10
  rw [if_pos h10]
  obtain ⟨v13,p13,r13⟩ := guard13 e r10
  by_cases h13 : (control s).previousUntil = -1
  case neg =>
    have skip : ¬due (control s) := fun h => h13 h.2.2.1
    rw [if_neg h13] at r13
    rw [if_neg skip,if_neg h13,List.append_nil]
    exact ⟨v13,(p0.trans (p7.trans (p10.trans p13))),r13⟩
  rw [if_pos h13] at r13
  rw [if_pos h13]
  obtain ⟨v16,p16,r16,arg16⟩ := configStep e r13
  obtain ⟨v23,p23,r23⟩ := guard23 e r16 arg16
  by_cases h23 : (threshold (control s).configured).toNat ≤ (control s).sent.toNat
  case neg =>
    have skip : ¬due (control s) := fun h => h23 h.2.2.2.1
    rw [if_neg h23] at r23
    rw [if_neg skip,if_neg h23,List.append_nil]
    exact ⟨v23,(p0.trans (p7.trans (p10.trans (p13.trans (p16.trans p23))))),r23⟩
  rw [if_pos h23] at r23
  rw [if_pos h23]
  obtain ⟨v26,p26,r26,arg26⟩ := guard26 e r23
  by_cases h26 : (control s).largest ≠ -1
  case neg =>
    have skip : ¬due (control s) := fun h => h26 h.2.2.2.2.1
    rw [if_neg h26] at r26
    rw [if_neg skip,if_neg h26,List.append_nil]
    exact ⟨v26,(p0.trans (p7.trans (p10.trans (p13.trans (p16.trans (p23.trans p26)))))),r26⟩
  rw [if_pos h26] at r26
  rw [if_pos h26]
  obtain ⟨v29,p29,r29⟩ := guard29 e r26 arg26
  by_cases h29 : (control s).first.toNat ≤ (control s).largest.toNat
  case neg =>
    have skip : ¬due (control s) := fun h => h29 h.2.2.2.2.2
    rw [if_neg h29] at r29
    rw [if_neg skip]
    exact ⟨v29,(p0.trans (p7.trans (p10.trans (p13.trans (p16.trans (p23.trans (p26.trans p29))))))),r29⟩
  rw [if_pos h29] at r29
  have yes : due (control s) := ⟨h7,h10,h13,h23,h26,h29⟩
  rw [if_pos yes]
  exact ⟨v29,(p0.trans (p7.trans (p10.trans (p13.trans (p16.trans (p23.trans (p26.trans p29))))))),r29⟩

theorem bound (base : Address) (s : State) : (pathLog base s).length ≤ 32 := by
  unfold pathLog decisionLog
  repeat' split
  all_goals simp [prefixLog,log7,log10,log13,configLog,log23,log26,log29]

end Quic.MaybeKeyUpdate.ARM64
