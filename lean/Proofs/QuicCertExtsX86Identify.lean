import Proofs.QuicCertExtsX86Insert

namespace Quic.CertExts.X86_64

open X86
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}



variable {d : Target} {i start : Nat} {critical : Bool}

def hostLengthLog (b : Buffers) : List Event :=
  [⟨b.entry + 693,4,[]⟩,
   ⟨b.entry + 697,2,[]⟩]

theorem hostLengthScope (e : Loaded load a) :
    Scoped os.profile a.b (hostLengthLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 693) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 697) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem hostLength (e : Loaded load a) (c : Posted a s 693 d i start critical) (len : d.width ≤ 2048) :
    ∃ t, Runs a (hostLengthLog a.b) s t ∧ bytes t.mem = bytes s.mem ∧
      Posted a t (if d.width ≠ 10 then 753 else 699) d i start critical := by
  have h := c.ready.active
  have cmp : (BitVec.ofNat 64 d.width ≠ 10#64) ↔ d.width ≠ 10 :=
    not_congr (natWord (j := 10) (by omega) (by decide))
  have p := h.atPC
  let u166 := op4983fb0a s
  have r165 := site165 e p
  have p166 : At a u166 697 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site166 e p166
  have flag : Cc.ne.eval u166.flags = decide (d.width ≠ 10) := by
    unfold u166 op4983fb0a
    dsimp only
    rw [different,c.widthWord]
    exact decide_eq_decide.mpr cmp
  let dest := a.b.entry + BitVec.ofNat 64 (if d.width ≠ 10 then 753 else 699)
  let u := {u166 with rip := dest}
  have jump : op7536 u166 = u := by
    unfold op7536 u dest
    rw [flag,p166.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 697#64 + 2 + 54 = a.b.entry + BitVec.ofNat 64 753 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 753 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r165.append (q)
  simp only [observe,p.pc,p166.pc,List.cons_append,List.nil_append] at path
  have live : Live a u (if d.width ≠ 10 then 753 else 699) := ⟨⟨rfl,p.live,p.frame⟩,h.stack,h.bank,h.ambient,h.out⟩
  exact ⟨u,path,rfl,⟨⟨live,c.ready.base,c.ready.pos,c.ready.stop,c.ready.table⟩,c.limit,c.first,c.widthWord,c.packedWord,c.criticalWord,c.lo,c.hi⟩⟩

def hostSuffixLog (b : Buffers) : List Event :=
  [⟨b.entry + 699,10,[]⟩,
   ⟨b.entry + 709,5,[(.read,localAt b 24,8)]⟩,
   ⟨b.entry + 714,2,[]⟩]

theorem hostSuffixScope (e : Loaded load a) :
    Scoped os.profile a.b (hostSuffixLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 699) (w := 10) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 709) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,localAt a.b 24,8) from .inr (.inr (Geometry.inStack (localCell g (by decide)).1))))) ?_
  refine Scoped.cons (g.observed (d := 714) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem hostSuffix (e : Loaded load a) (c : Posted a s 699 d i start critical) :
    ∃ t, Runs a (hostSuffixLog a.b) s t ∧ bytes t.mem = bytes s.mem ∧
      Posted a t (if d.suffix ≠ 73185158820921601#64 then 753 else 716) d i start critical := by
  have h := c.ready.active
  have p := h.atPC
  let u168 := op48b801015aa283010401 s
  have r167 := site167 e p
  have p168 : At a u168 709 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 10 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u169 := op4839442418 u168
  have r168 := site168 e p168
  have p169 : At a u169 714 := by
    refine ⟨?_,p168.live,p168.frame⟩
    change u168.rip + 5 = _
    rw [p168.pc,BitVec.add_assoc]
    rfl
  have q := site169 e p169
  have ptr : u168.regs.rsp+24 = localAt a.b 24 := by
    change s.regs.rsp+24 = _
    rw [h.stack];rfl
  have flag : Cc.ne.eval u169.flags = decide (d.suffix ≠ 73185158820921601#64) := by
    have bits : Value.trunc .q u168.regs.rax = 73185158820921601#64 := by rw [Value.trunc_q];rfl
    unfold u169 op4839442418
    dsimp only
    rw [different,bits,ptr,readLocal (s := u168) e (by decide) c.packedWord]
  let dest := a.b.entry + BitVec.ofNat 64 (if d.suffix ≠ 73185158820921601#64 then 753 else 716)
  let u := {u169 with rip := dest}
  have jump : op7525 u169 = u := by
    unfold op7525 u dest
    rw [flag,p169.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 714#64 + 2 + 37 = a.b.entry + BitVec.ofNat 64 753 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 753 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r167.append (r168.append (q))
  simp only [observe,p.pc,p168.pc,p169.pc,List.cons_append,List.nil_append] at path
  simp only [Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false,
    show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _,ptr] at path
  have live : Live a u (if d.suffix ≠ 73185158820921601#64 then 753 else 716) := ⟨⟨rfl,p.live,p.frame⟩,h.stack,h.bank,h.ambient,h.out⟩
  exact ⟨u,path,rfl,⟨⟨live,c.ready.base,c.ready.pos,c.ready.stop,c.ready.table⟩,c.limit,c.first,c.widthWord,c.packedWord,c.criticalWord,c.lo,c.hi⟩⟩

def optionalLog (b : Buffers) : List Event :=
  [⟨b.entry + 753,6,[(.read,localAt b 16,8)]⟩,
   ⟨b.entry + 759,2,[]⟩]

theorem optionalScope (e : Loaded load a) :
    Scoped os.profile a.b (optionalLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 753) (w := 6) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,localAt a.b 16,8) from .inr (.inr (Geometry.inStack (localCell g (by decide)).1))))) ?_
  refine Scoped.cons (g.observed (d := 759) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem optional (e : Loaded load a) (c : Posted a s 753 d i start critical) :
    ∃ t, Runs a (optionalLog a.b) s t ∧ bytes t.mem = bytes s.mem ∧
      Posted a t (if critical = false then 834 else 761) d i start critical := by
  have h := c.ready.active
  have p := h.atPC
  let u180 := op48837c241000 s
  have r179 := site179 e p
  have p180 : At a u180 759 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 6 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site180 e p180
  have ptr : s.regs.rsp+16 = localAt a.b 16 := by
    change s.regs.rsp+16 = _
    rw [h.stack];rfl
  have flag : Cc.e.eval u180.flags = decide (critical = false) := by
    unfold u180 op48837c241000
    dsimp only
    rw [sameWord,ptr,readLocal (s := s) e (by decide) c.criticalWord]
    cases critical <;> rfl
  let dest := a.b.entry + BitVec.ofNat 64 (if critical = false then 834 else 761)
  let u := {u180 with rip := dest}
  have jump : op7449 u180 = u := by
    unfold op7449 u dest
    rw [flag,p180.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 759#64 + 2 + 73 = a.b.entry + BitVec.ofNat 64 834 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 834 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r179.append (q)
  simp only [observe,p.pc,p180.pc,List.cons_append,List.nil_append] at path
  simp only [Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false,
    show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _,ptr] at path
  have live : Live a u (if critical = false then 834 else 761) := ⟨⟨rfl,p.live,p.frame⟩,h.stack,h.bank,h.ambient,h.out⟩
  exact ⟨u,path,rfl,⟨⟨live,c.ready.base,c.ready.pos,c.ready.stop,c.ready.table⟩,c.limit,c.first,c.widthWord,c.packedWord,c.criticalWord,c.lo,c.hi⟩⟩

def standardLengthLog (b : Buffers) : List Event :=
  [⟨b.entry + 761,4,[]⟩,
   ⟨b.entry + 765,2,[]⟩]

theorem standardLengthScope (e : Loaded load a) :
    Scoped os.profile a.b (standardLengthLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 761) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 765) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem standardLength (e : Loaded load a) (c : Posted a s 761 d i start critical) (len : d.width ≤ 2048) :
    ∃ t, Runs a (standardLengthLog a.b) s t ∧ bytes t.mem = bytes s.mem ∧
      Posted a t (if d.width ≠ 3 then 864 else 767) d i start critical := by
  have h := c.ready.active
  have cmp : (BitVec.ofNat 64 d.width ≠ 3#64) ↔ d.width ≠ 3 :=
    not_congr (natWord (j := 3) (by omega) (by decide))
  have p := h.atPC
  let u182 := op4983fb03 s
  have r181 := site181 e p
  have p182 : At a u182 765 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site182 e p182
  have flag : Cc.ne.eval u182.flags = decide (d.width ≠ 3) := by
    unfold u182 op4983fb03
    dsimp only
    rw [different,c.widthWord]
    exact decide_eq_decide.mpr cmp
  let dest := a.b.entry + BitVec.ofNat 64 (if d.width ≠ 3 then 864 else 767)
  let u := {u182 with rip := dest}
  have jump : op7561 u182 = u := by
    unfold op7561 u dest
    rw [flag,p182.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 765#64 + 2 + 97 = a.b.entry + BitVec.ofNat 64 864 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 864 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r181.append (q)
  simp only [observe,p.pc,p182.pc,List.cons_append,List.nil_append] at path
  have live : Live a u (if d.width ≠ 3 then 864 else 767) := ⟨⟨rfl,p.live,p.frame⟩,h.stack,h.bank,h.ambient,h.out⟩
  exact ⟨u,path,rfl,⟨⟨live,c.ready.base,c.ready.pos,c.ready.stop,c.ready.table⟩,c.limit,c.first,c.widthWord,c.packedWord,c.criticalWord,c.lo,c.hi⟩⟩

end Quic.CertExts.X86_64
