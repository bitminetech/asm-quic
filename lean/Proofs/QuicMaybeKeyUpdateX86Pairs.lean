import Proofs.QuicMaybeKeyUpdateX86Ready

namespace Quic.MaybeKeyUpdate.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.MaybeKeyUpdate.Registered
open Quic.MessageHash

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {base : Val} {s t u : Cpu} {a : Val}

open Quic.NextRxKeys.X86_64 (wordRead)

private theorem reject {p : Prop} [Decidable p] (h : p) : decide (¬p) = false :=
  decide_eq_false fun no => no h

theorem test4 (e : Start base s) (r : Ready base s t 4) :
    ∃ u, Path base t [⟨base+4,5,[(.read,s.regs.rbx+8,8)]⟩,⟨base+9,2,[]⟩] u ∧
      Ready base s u (if (control s).state = 2 then 11 else 99) := by
  have pc : t.rip = base+4 := r.pc
  have p := single4 (r.image e) pc r.live
  rw [r.owner] at p
  let v := op4 t
  have next : v.rip = base+9 := by
    change t.rip+5 = _
    rw [pc,BitVec.add_assoc];rfl
  have q := single9 (s:=v) (r.image e) next r.live
  have flag : Cc.ne.eval v.flags = decide (¬ ((control s).state = 2)) := by
    simp [v,op4,differentFlag,r.owner,r.memory,wordRead,control,gate]
  have fall : v.rip+2#64 = base+11 := by rw [next,BitVec.add_assoc];rfl
  have skip : v.rip+2#64+88 = base+99 := by rw [fall,BitVec.add_assoc];rfl
  have valid : canonical (base+99) = true := e.codeValid 99 (by decide)
  by_cases yes : (control s).state = 2
  · let u := {v with rip := base+11}
    have eq : op9 v = u := by
      simp only [op9,flag,reject yes,Bool.false_eq_true,if_false,fall];rfl
    rw [eq] at q
    rw [if_pos yes]
    exact ⟨u,p.trans q,⟨rfl,r.live,r.forward,r.saved,r.stack,r.memory⟩⟩
  · let u := {v with rip := base+99}
    have eq : op9 v = u := by
      simp only [op9,flag,decide_eq_true yes,if_true,Cpu.setRipChecked,skip,valid];rfl
    rw [eq] at q
    rw [if_neg yes]
    exact ⟨u,p.trans q,⟨rfl,r.live,r.forward,r.saved,r.stack,r.memory⟩⟩

theorem test11 (e : Start base s) (r : Ready base s t 11) :
    ∃ u, Path base t [⟨base+11,8,[(.read,s.regs.rbx+72,8)]⟩,⟨base+19,2,[]⟩] u ∧
      Ready base s u (if (control s).flags &&& 8 ≠ 0 then 21 else 99) := by
  have pc : t.rip = base+11 := r.pc
  have p := single11 (r.image e) pc r.live
  rw [r.owner] at p
  let v := op11 t
  have next : v.rip = base+19 := by
    change t.rip+8 = _
    rw [pc,BitVec.add_assoc];rfl
  have q := single19 (s:=v) (r.image e) next r.live
  have flag : Cc.e.eval v.flags = decide (¬ ((control s).flags &&& 8 ≠ 0)) := by
    simp [v,op11,testFlag,r.owner,r.memory,wordRead,control,gate]
  have fall : v.rip+2#64 = base+21 := by rw [next,BitVec.add_assoc];rfl
  have skip : v.rip+2#64+78 = base+99 := by rw [fall,BitVec.add_assoc];rfl
  have valid : canonical (base+99) = true := e.codeValid 99 (by decide)
  by_cases yes : (control s).flags &&& 8 ≠ 0
  · let u := {v with rip := base+21}
    have eq : op19 v = u := by
      simp only [op19,flag,reject yes,Bool.false_eq_true,if_false,fall];rfl
    rw [eq] at q
    rw [if_pos yes]
    exact ⟨u,p.trans q,⟨rfl,r.live,r.forward,r.saved,r.stack,r.memory⟩⟩
  · let u := {v with rip := base+99}
    have eq : op19 v = u := by
      simp only [op19,flag,decide_eq_true yes,if_true,Cpu.setRipChecked,skip,valid];rfl
    rw [eq] at q
    rw [if_neg yes]
    exact ⟨u,p.trans q,⟨rfl,r.live,r.forward,r.saved,r.stack,r.memory⟩⟩

theorem test21 (e : Start base s) (r : Ready base s t 21) :
    ∃ u, Path base t [⟨base+21,8,[(.read,s.regs.rbx+2008,8)]⟩,⟨base+29,2,[]⟩] u ∧
      Ready base s u (if (control s).previousUntil = -1 then 31 else 99) := by
  have pc : t.rip = base+21 := r.pc
  have p := single21 (r.image e) pc r.live
  rw [r.owner] at p
  let v := op21 t
  have next : v.rip = base+29 := by
    change t.rip+8 = _
    rw [pc,BitVec.add_assoc];rfl
  have q := single29 (s:=v) (r.image e) next r.live
  have flag : Cc.ne.eval v.flags = decide (¬ ((control s).previousUntil = -1)) := by
    simp [v,op21,differentFlag,r.owner,r.memory,wordRead,control,gate]
  have fall : v.rip+2#64 = base+31 := by rw [next,BitVec.add_assoc];rfl
  have skip : v.rip+2#64+68 = base+99 := by rw [fall,BitVec.add_assoc];rfl
  have valid : canonical (base+99) = true := e.codeValid 99 (by decide)
  by_cases yes : (control s).previousUntil = -1
  · let u := {v with rip := base+31}
    have eq : op29 v = u := by
      simp only [op29,flag,reject yes,Bool.false_eq_true,if_false,fall];rfl
    rw [eq] at q
    rw [if_pos yes]
    exact ⟨u,p.trans q,⟨rfl,r.live,r.forward,r.saved,r.stack,r.memory⟩⟩
  · let u := {v with rip := base+99}
    have eq : op29 v = u := by
      simp only [op29,flag,decide_eq_true yes,if_true,Cpu.setRipChecked,skip,valid];rfl
    rw [eq] at q
    rw [if_neg yes]
    exact ⟨u,p.trans q,⟨rfl,r.live,r.forward,r.saved,r.stack,r.memory⟩⟩

theorem test38 (e : Start base s) (r : Ready base s t 38)
    (arg : t.regs.rcx = (control s).configured) :
    ∃ u, Path base t [⟨base+38,3,[]⟩,⟨base+41,2,[]⟩] u ∧
      Ready base s u (if (control s).configured = 0 then 43 else 48) ∧ u.regs.rcx = (control s).configured := by
  have pc : t.rip = base+38 := r.pc
  have p := single38 (r.image e) pc r.live
  let v := op38 t
  have next : v.rip = base+41 := by
    change t.rip+3 = _
    rw [pc,BitVec.add_assoc];rfl
  have q := single41 (s:=v) (r.image e) next r.live
  have flag : Cc.ne.eval v.flags = decide (¬ ((control s).configured = 0)) := by
    simp [v,op38,testNotFlag,arg,control,gate]
  have fall : v.rip+2#64 = base+43 := by rw [next,BitVec.add_assoc];rfl
  have skip : v.rip+2#64+5 = base+48 := by rw [fall,BitVec.add_assoc];rfl
  have valid : canonical (base+48) = true := e.codeValid 48 (by decide)
  by_cases yes : (control s).configured = 0
  · let u := {v with rip := base+43}
    have eq : op41 v = u := by
      simp only [op41,flag,reject yes,Bool.false_eq_true,if_false,fall];rfl
    rw [eq] at q
    rw [if_pos yes]
    exact ⟨u,p.trans q,⟨rfl,r.live,r.forward,r.saved,r.stack,r.memory⟩,arg⟩
  · let u := {v with rip := base+48}
    have eq : op41 v = u := by
      simp only [op41,flag,decide_eq_true yes,if_true,Cpu.setRipChecked,skip,valid];rfl
    rw [eq] at q
    rw [if_neg yes]
    exact ⟨u,p.trans q,⟨rfl,r.live,r.forward,r.saved,r.stack,r.memory⟩,arg⟩

theorem test48 (e : Start base s) (r : Ready base s t 48)
    (arg : t.regs.rcx = threshold (control s).configured) :
    ∃ u, Path base t [⟨base+48,7,[(.read,s.regs.rbx+2016,8)]⟩,⟨base+55,2,[]⟩] u ∧
      Ready base s u (if (threshold (control s).configured).toNat ≤ (control s).sent.toNat then 57 else 99) := by
  have pc : t.rip = base+48 := r.pc
  have p := single48 (r.image e) pc r.live
  rw [r.owner] at p
  let v := op48 t
  have next : v.rip = base+55 := by
    change t.rip+7 = _
    rw [pc,BitVec.add_assoc];rfl
  have q := single55 (s:=v) (r.image e) next r.live
  have flag : Cc.b.eval v.flags = decide (¬ ((threshold (control s).configured).toNat ≤ (control s).sent.toNat)) := by
    simp [v,op48,lessFlag,r.owner,r.memory,wordRead,arg,control,gate]
  have fall : v.rip+2#64 = base+57 := by rw [next,BitVec.add_assoc];rfl
  have skip : v.rip+2#64+42 = base+99 := by rw [fall,BitVec.add_assoc];rfl
  have valid : canonical (base+99) = true := e.codeValid 99 (by decide)
  by_cases yes : (threshold (control s).configured).toNat ≤ (control s).sent.toNat
  · let u := {v with rip := base+57}
    have eq : op55 v = u := by
      simp only [op55,flag,reject yes,Bool.false_eq_true,if_false,fall];rfl
    rw [eq] at q
    rw [if_pos yes]
    exact ⟨u,p.trans q,⟨rfl,r.live,r.forward,r.saved,r.stack,r.memory⟩⟩
  · let u := {v with rip := base+99}
    have eq : op55 v = u := by
      simp only [op55,flag,decide_eq_true yes,if_true,Cpu.setRipChecked,skip,valid];rfl
    rw [eq] at q
    rw [if_neg yes]
    exact ⟨u,p.trans q,⟨rfl,r.live,r.forward,r.saved,r.stack,r.memory⟩⟩

theorem test64 (e : Start base s) (r : Ready base s t 64)
    (arg : t.regs.rax = (control s).largest) :
    ∃ u, Path base t [⟨base+64,4,[]⟩,⟨base+68,2,[]⟩] u ∧
      Ready base s u (if (control s).largest ≠ -1 then 70 else 99) ∧ u.regs.rax = (control s).largest := by
  have pc : t.rip = base+64 := r.pc
  have p := single64 (r.image e) pc r.live
  let v := op64 t
  have next : v.rip = base+68 := by
    change t.rip+4 = _
    rw [pc,BitVec.add_assoc];rfl
  have q := single68 (s:=v) (r.image e) next r.live
  have flag : Cc.e.eval v.flags = decide (¬ ((control s).largest ≠ -1)) := by
    simp [v,op64,equalFlag,arg,control,gate]
  have fall : v.rip+2#64 = base+70 := by rw [next,BitVec.add_assoc];rfl
  have skip : v.rip+2#64+29 = base+99 := by rw [fall,BitVec.add_assoc];rfl
  have valid : canonical (base+99) = true := e.codeValid 99 (by decide)
  by_cases yes : (control s).largest ≠ -1
  · let u := {v with rip := base+70}
    have eq : op68 v = u := by
      simp only [op68,flag,reject yes,Bool.false_eq_true,if_false,fall];rfl
    rw [eq] at q
    rw [if_pos yes]
    exact ⟨u,p.trans q,⟨rfl,r.live,r.forward,r.saved,r.stack,r.memory⟩,arg⟩
  · let u := {v with rip := base+99}
    have eq : op68 v = u := by
      simp only [op68,flag,decide_eq_true yes,if_true,Cpu.setRipChecked,skip,valid];rfl
    rw [eq] at q
    rw [if_neg yes]
    exact ⟨u,p.trans q,⟨rfl,r.live,r.forward,r.saved,r.stack,r.memory⟩,arg⟩

theorem test70 (e : Start base s) (r : Ready base s t 70)
    (arg : t.regs.rax = (control s).largest) :
    ∃ u, Path base t [⟨base+70,7,[(.read,s.regs.rbx+2024,8)]⟩,⟨base+77,2,[]⟩] u ∧
      Ready base s u (if (control s).first.toNat ≤ (control s).largest.toNat then 79 else 99) := by
  have pc : t.rip = base+70 := r.pc
  have p := single70 (r.image e) pc r.live
  rw [r.owner] at p
  let v := op70 t
  have next : v.rip = base+77 := by
    change t.rip+7 = _
    rw [pc,BitVec.add_assoc];rfl
  have q := single77 (s:=v) (r.image e) next r.live
  have flag : Cc.b.eval v.flags = decide (¬ ((control s).first.toNat ≤ (control s).largest.toNat)) := by
    simp [v,op70,lessFlag,r.owner,r.memory,wordRead,arg,control,gate]
  have fall : v.rip+2#64 = base+79 := by rw [next,BitVec.add_assoc];rfl
  have skip : v.rip+2#64+20 = base+99 := by rw [fall,BitVec.add_assoc];rfl
  have valid : canonical (base+99) = true := e.codeValid 99 (by decide)
  by_cases yes : (control s).first.toNat ≤ (control s).largest.toNat
  · let u := {v with rip := base+79}
    have eq : op77 v = u := by
      simp only [op77,flag,reject yes,Bool.false_eq_true,if_false,fall];rfl
    rw [eq] at q
    rw [if_pos yes]
    exact ⟨u,p.trans q,⟨rfl,r.live,r.forward,r.saved,r.stack,r.memory⟩⟩
  · let u := {v with rip := base+99}
    have eq : op77 v = u := by
      simp only [op77,flag,decide_eq_true yes,if_true,Cpu.setRipChecked,skip,valid];rfl
    rw [eq] at q
    rw [if_neg yes]
    exact ⟨u,p.trans q,⟨rfl,r.live,r.forward,r.saved,r.stack,r.memory⟩⟩

end Quic.MaybeKeyUpdate.X86_64
