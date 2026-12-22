import Proofs.QuicMaybeKeyUpdateX86Pairs

namespace Quic.MaybeKeyUpdate.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.MaybeKeyUpdate.Registered
open Quic.MessageHash

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {base : Val} {s t u : Cpu} {a : Val}


def configLog (base st : Val) (g : Gate) : List Event :=
  [⟨base+31,7,[(.read,st+200,8)]⟩,⟨base+38,3,[]⟩,⟨base+41,2,[]⟩] ++
    if g.configured = 0 then [⟨base+43,5,[]⟩] else []

theorem configStep (e : Start base s) (r : Ready base s t 31) :
    ∃ u, Path base t (configLog base s.regs.r15 (control s)) u ∧ Ready base s u 48 ∧
      u.regs.rcx = threshold (control s).configured := by
  obtain ⟨a,p,ra,arg⟩ := load31 e r
  obtain ⟨b,q,rb,keep⟩ := test38 e ra arg
  unfold configLog threshold
  by_cases z : (control s).configured = 0
  · rw [if_pos z] at rb
    obtain ⟨u,k,ru,v⟩ := load43 e rb
    rw [if_pos z,if_pos z]
    exact ⟨u,p.trans (q.trans k),ru,v⟩
  · rw [if_neg z] at rb
    rw [if_neg z,if_neg z,List.append_nil]
    exact ⟨b,p.trans q,rb,keep⟩

def decisionLog (base conn st : Val) (g : Gate) : List Event :=
  [⟨base+0,4,[]⟩] ++
  [⟨base+4,5,[(.read,conn+8,8)]⟩,⟨base+9,2,[]⟩] ++
  (if g.state = 2 then
  [⟨base+11,8,[(.read,conn+72,8)]⟩,⟨base+19,2,[]⟩] ++
  (if g.flags &&& 8 ≠ 0 then
  [⟨base+21,8,[(.read,conn+2008,8)]⟩,⟨base+29,2,[]⟩] ++
  (if g.previousUntil = -1 then
  configLog base st g ++
  [⟨base+48,7,[(.read,conn+2016,8)]⟩,⟨base+55,2,[]⟩] ++
  (if (threshold g.configured).toNat ≤ g.sent.toNat then
  [⟨base+57,7,[(.read,conn+1352,8)]⟩] ++
  [⟨base+64,4,[]⟩,⟨base+68,2,[]⟩] ++
  (if g.largest ≠ -1 then
  [⟨base+70,7,[(.read,conn+2024,8)]⟩,⟨base+77,2,[]⟩] else []) else []) else []) else []) else [])

theorem decision (e : Start base s) :
    ∃ u, Path base s (decisionLog base s.regs.rbx s.regs.r15 (control s)) u ∧
      Ready base s u (if due (control s) then 79 else 99) := by
  obtain ⟨p0,r0⟩ := entryStep e
  unfold decisionLog
  obtain ⟨v4,p4,r4⟩ := test4 e r0
  by_cases h4 : (control s).state = 2
  case neg =>
    have skip : ¬due (control s) := fun h => h4 h.1
    rw [if_neg h4] at r4
    rw [if_neg skip,if_neg h4,List.append_nil]
    exact ⟨v4,(p0.trans p4),r4⟩
  rw [if_pos h4] at r4
  rw [if_pos h4]
  obtain ⟨v11,p11,r11⟩ := test11 e r4
  by_cases h11 : (control s).flags &&& 8 ≠ 0
  case neg =>
    have skip : ¬due (control s) := fun h => h11 h.2.1
    rw [if_neg h11] at r11
    rw [if_neg skip,if_neg h11,List.append_nil]
    exact ⟨v11,(p0.trans (p4.trans p11)),r11⟩
  rw [if_pos h11] at r11
  rw [if_pos h11]
  obtain ⟨v21,p21,r21⟩ := test21 e r11
  by_cases h21 : (control s).previousUntil = -1
  case neg =>
    have skip : ¬due (control s) := fun h => h21 h.2.2.1
    rw [if_neg h21] at r21
    rw [if_neg skip,if_neg h21,List.append_nil]
    exact ⟨v21,(p0.trans (p4.trans (p11.trans p21))),r21⟩
  rw [if_pos h21] at r21
  rw [if_pos h21]
  obtain ⟨v31,p31,r31,arg31⟩ := configStep e r21
  obtain ⟨v48,p48,r48⟩ := test48 e r31 arg31
  by_cases h48 : (threshold (control s).configured).toNat ≤ (control s).sent.toNat
  case neg =>
    have skip : ¬due (control s) := fun h => h48 h.2.2.2.1
    rw [if_neg h48] at r48
    rw [if_neg skip,if_neg h48,List.append_nil]
    exact ⟨v48,(p0.trans (p4.trans (p11.trans (p21.trans (p31.trans p48))))),r48⟩
  rw [if_pos h48] at r48
  rw [if_pos h48]
  simp only [List.append_assoc]
  obtain ⟨v57,p57,r57,arg57⟩ := load57 e r48
  obtain ⟨v64,p64,r64,arg64⟩ := test64 e r57 arg57
  by_cases h64 : (control s).largest ≠ -1
  case neg =>
    have skip : ¬due (control s) := fun h => h64 h.2.2.2.2.1
    rw [if_neg h64] at r64
    rw [if_neg skip,if_neg h64,List.append_nil]
    exact ⟨v64,(p0.trans (p4.trans (p11.trans (p21.trans (p31.trans (p48.trans (p57.trans p64))))))),r64⟩
  rw [if_pos h64] at r64
  rw [if_pos h64]
  obtain ⟨v70,p70,r70⟩ := test70 e r64 arg64
  by_cases h70 : (control s).first.toNat ≤ (control s).largest.toNat
  case neg =>
    have skip : ¬due (control s) := fun h => h70 h.2.2.2.2.2
    rw [if_neg h70] at r70
    rw [if_neg skip]
    exact ⟨v70,(p0.trans (p4.trans (p11.trans (p21.trans (p31.trans (p48.trans (p57.trans (p64.trans p70)))))))),r70⟩
  rw [if_pos h70] at r70
  have yes : due (control s) := ⟨h4,h11,h21,h48,h64,h70⟩
  rw [if_pos yes]
  exact ⟨v70,(p0.trans (p4.trans (p11.trans (p21.trans (p31.trans (p48.trans (p57.trans (p64.trans p70)))))))),r70⟩

end Quic.MaybeKeyUpdate.X86_64
