import Proofs.QuicInitialDeriveX86Copy
import Proofs.QuicExpandLabelX86If

namespace Quic.InitialDerive.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InitialDerive.Registered
open Quic.HkdfExtract (atByte within Delta inside plus)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

structure Aligned (base : Val) (s t : Cpu) (src : Val) (off k n : Nat) : Prop extends At base s t off where
  fromAddr : t.regs.rsi = src
  dest : t.regs.rdi = spot s k
  amount : t.regs.rdx = BitVec.ofNat 64 n

def Kept (s : Cpu) (m l : Mem) :=
  ∀ i, 1568 ≤ i → i < 1664 → l.read (spot s i) = m.read (spot s i)

def saltAlignLog (base : Val) : List Event :=
  [⟨base+71,3,[]⟩,⟨base+74,3,[]⟩,⟨base+77,3,[]⟩,⟨base+80,2,[]⟩]

theorem saltAlign (h : Aligned base s t src 71 k n) (e : Entry os base s)
    (aligned : Quic.SendVN.alignedPair (spot s k) src) :
    ∃ u, Path base t (saltAlignLog base) u ∧ Aligned base s u src 82 k n ∧ u.mem = t.mem := by
  have code := h.fixed.code e
  have pc71 : t.rip = base+71 := h.pc
  have p71 := single71 (s:=t) code pc71 h.live
  let z74 := op71 t
  have pc74 : z74.rip = base+74 := by
    change t.rip+3 = _
    rw [pc71,BitVec.add_assoc];rfl
  have p74 := single74 (s:=z74) code pc74 h.live
  let z77 := op74 z74
  have pc77 : z77.rip = base+77 := by
    change z74.rip+3 = _
    rw [pc74,BitVec.add_assoc];rfl
  have p77 := single77 (s:=z77) code pc77 h.live
  let z80 := op77 z77
  have pc80 : z80.rip = base+80 := by
    change z77.rip+3 = _
    rw [pc77,BitVec.add_assoc];rfl
  have p80 := single80 (s:=z80) code pc80 h.live
  have al : Quic.SendVN.alignedPair t.regs.rdi t.regs.rsi := by
    rw [h.dest,h.fromAddr]
    exact aligned
  have no : Cc.ne.eval z80.flags = false := by
    change Cc.ne.eval (Flags.logic .b ((t.regs.rdi ||| t.regs.rsi) &&& 7)
      z77.undefBit.1 z77.flags) = _
    rw [Quic.ExpandLabel.X86_64.flagEq,decide_eq_true al];rfl
  unfold op80 at p80
  rw [no,if_neg (by decide)] at p80
  have pc82 : z80.rip+2 = base+82 := by rw [pc80,BitVec.add_assoc];rfl
  exact ⟨{z80 with rip := z80.rip+2#64},p71.trans (p74.trans (p77.trans p80)),
    ⟨⟨pc82,h.live,h.df,h.sp,h.size,h.dst,h.cid,h.fixed⟩,h.fromAddr,h.dest,h.amount⟩,rfl⟩

def saltStoreLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+82,8,[(.write,spot s 1856,8)]⟩,⟨base+90,4,[]⟩,
   ⟨base+94,8,[(.write,spot s 1864,8)]⟩,⟨base+102,8,[]⟩,
   ⟨base+110,5,[(.write,spot s 1536-8,8)]⟩]

theorem Aligned.saltPush (h : Aligned base s t src 82 k n) (e : Entry os base s)
    (can : canonical (copyPC base) = true) :
    ∃ u, Path base t (saltStoreLog base s) u ∧ ForCopy base s u src k n 115 ∧ Kept s t.mem u.mem := by
  have pc82 : t.rip = base+82 := h.pc
  have a : t.regs.rsp+320 = spot s 1856 := by rw [h.sp];exact plus _ 1536 320
  have b : t.regs.rsp+328 = spot s 1864 := by rw [h.sp];exact plus _ 1536 328
  have code := h.fixed.code e
  have d1 := stored t.mem s e t.regs.rdx (i:=1856) (by decide)
  rw [← a] at d1
  have r1 : Fixed s (op82 t).mem := h.fixed.next e d1 (by decide)
  have code1 := r1.code e
  have p82 := single82 (s:=t) code pc82 h.live
  let z90 := op82 t
  have pc90 : z90.rip = base+90 := by
    change t.rip+8 = _
    rw [pc82,BitVec.add_assoc];rfl
  have p90 := single90 (s:=z90) code1 pc90 h.live
  let z94 := op90 z90
  have pc94 : z94.rip = base+94 := by
    change z90.rip+4 = _
    rw [pc90,BitVec.add_assoc];rfl
  have p94 := single94 (s:=z94) code1 pc94 h.live
  let z102 := op94 z94
  have pc102 : z102.rip = base+102 := by
    change z94.rip+8 = _
    rw [pc94,BitVec.add_assoc];rfl
  have d2 := stored z94.mem s e z94.regs.rcx (i:=1864) (by decide)
  have b' : z94.regs.rsp+328 = spot s 1864 := b
  rw [← b'] at d2
  have r2 : Fixed s z102.mem := r1.next e d2 (by decide)
  have code2 := r2.code e
  have p102 := single102 (s:=z102) code2 pc102 h.live
  let z110 := op102 z102
  have pc110 : z110.rip = base+110 := by
    change z102.rip+8 = _
    rw [pc102,BitVec.add_assoc];rfl
  have q := call110 (s:=s) (t:=z110) code2 pc110 h.live h.sp can
  have d3 := stored z110.mem s e (base+115) (i:=1528) (by decide)
  rw [a] at p82
  rw [b'] at p94
  refine ⟨invoke s z110 (copyPC base) (base+115),p82.trans (p90.trans (p94.trans (p102.trans q))),
    ⟨rfl,h.live,h.df,rfl,h.size,h.dst,h.cid,r2.next e d3 (by decide),h.fromAddr,h.dest,a,?_,read_write_word _ _ _⟩,?_⟩
  · exact (wordKept e d3 (k:=1856) (by decide) (by decide) (by decide)).trans
      ((wordKept e d2 (k:=1856) (by decide) (by decide) (by decide)).trans (by
        change (t.mem.writeSize .q (t.regs.rsp+320) t.regs.rdx).readSize .q (spot s 1856) = _
        rw [a,read_write_word,h.amount]))
  · intro i lo hi
    exact (d3.kept e.stack (by decide) (by omega) (by omega)).trans
      ((d2.kept e.stack (by decide) (by omega) (by omega)).trans
       (d1.kept e.stack (by decide) (by omega) (by omega)))

def cidAlignLog (base : Val) : List Event :=
  [⟨base+176,3,[]⟩,⟨base+179,3,[]⟩,⟨base+182,3,[]⟩,⟨base+185,2,[]⟩]

theorem cidAlign (h : Aligned base s t src 176 k n) (e : Entry os base s)
    (aligned : Quic.SendVN.alignedPair (spot s k) src) :
    ∃ u, Path base t (cidAlignLog base) u ∧ Aligned base s u src 187 k n ∧ u.mem = t.mem := by
  have code := h.fixed.code e
  have pc176 : t.rip = base+176 := h.pc
  have p176 := single176 (s:=t) code pc176 h.live
  let z179 := op176 t
  have pc179 : z179.rip = base+179 := by
    change t.rip+3 = _
    rw [pc176,BitVec.add_assoc];rfl
  have p179 := single179 (s:=z179) code pc179 h.live
  let z182 := op179 z179
  have pc182 : z182.rip = base+182 := by
    change z179.rip+3 = _
    rw [pc179,BitVec.add_assoc];rfl
  have p182 := single182 (s:=z182) code pc182 h.live
  let z185 := op182 z182
  have pc185 : z185.rip = base+185 := by
    change z182.rip+3 = _
    rw [pc182,BitVec.add_assoc];rfl
  have p185 := single185 (s:=z185) code pc185 h.live
  have al : Quic.SendVN.alignedPair t.regs.rdi t.regs.rsi := by
    rw [h.dest,h.fromAddr]
    exact aligned
  have no : Cc.ne.eval z185.flags = false := by
    change Cc.ne.eval (Flags.logic .b ((t.regs.rdi ||| t.regs.rsi) &&& 7)
      z182.undefBit.1 z182.flags) = _
    rw [Quic.ExpandLabel.X86_64.flagEq,decide_eq_true al];rfl
  unfold op185 at p185
  rw [no,if_neg (by decide)] at p185
  have pc187 : z185.rip+2 = base+187 := by rw [pc185,BitVec.add_assoc];rfl
  exact ⟨{z185 with rip := z185.rip+2#64},p176.trans (p179.trans (p182.trans p185)),
    ⟨⟨pc187,h.live,h.df,h.sp,h.size,h.dst,h.cid,h.fixed⟩,h.fromAddr,h.dest,h.amount⟩,rfl⟩

def cidStoreLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+187,8,[(.write,spot s 1856,8)]⟩,⟨base+195,4,[]⟩,
   ⟨base+199,8,[(.write,spot s 1864,8)]⟩,⟨base+207,8,[]⟩,
   ⟨base+215,5,[(.write,spot s 1536-8,8)]⟩]

theorem Aligned.cidPush (h : Aligned base s t src 187 k n) (e : Entry os base s)
    (can : canonical (copyPC base) = true) :
    ∃ u, Path base t (cidStoreLog base s) u ∧ ForCopy base s u src k n 220 ∧ Kept s t.mem u.mem := by
  have pc187 : t.rip = base+187 := h.pc
  have a : t.regs.rsp+320 = spot s 1856 := by rw [h.sp];exact plus _ 1536 320
  have b : t.regs.rsp+328 = spot s 1864 := by rw [h.sp];exact plus _ 1536 328
  have code := h.fixed.code e
  have d1 := stored t.mem s e t.regs.rdx (i:=1856) (by decide)
  rw [← a] at d1
  have r1 : Fixed s (op187 t).mem := h.fixed.next e d1 (by decide)
  have code1 := r1.code e
  have p187 := single187 (s:=t) code pc187 h.live
  let z195 := op187 t
  have pc195 : z195.rip = base+195 := by
    change t.rip+8 = _
    rw [pc187,BitVec.add_assoc];rfl
  have p195 := single195 (s:=z195) code1 pc195 h.live
  let z199 := op195 z195
  have pc199 : z199.rip = base+199 := by
    change z195.rip+4 = _
    rw [pc195,BitVec.add_assoc];rfl
  have p199 := single199 (s:=z199) code1 pc199 h.live
  let z207 := op199 z199
  have pc207 : z207.rip = base+207 := by
    change z199.rip+8 = _
    rw [pc199,BitVec.add_assoc];rfl
  have d2 := stored z199.mem s e z199.regs.rcx (i:=1864) (by decide)
  have b' : z199.regs.rsp+328 = spot s 1864 := b
  rw [← b'] at d2
  have r2 : Fixed s z207.mem := r1.next e d2 (by decide)
  have code2 := r2.code e
  have p207 := single207 (s:=z207) code2 pc207 h.live
  let z215 := op207 z207
  have pc215 : z215.rip = base+215 := by
    change z207.rip+8 = _
    rw [pc207,BitVec.add_assoc];rfl
  have q := call215 (s:=s) (t:=z215) code2 pc215 h.live h.sp can
  have d3 := stored z215.mem s e (base+220) (i:=1528) (by decide)
  rw [a] at p187
  rw [b'] at p199
  refine ⟨invoke s z215 (copyPC base) (base+220),p187.trans (p195.trans (p199.trans (p207.trans q))),
    ⟨rfl,h.live,h.df,rfl,h.size,h.dst,h.cid,r2.next e d3 (by decide),h.fromAddr,h.dest,a,?_,read_write_word _ _ _⟩,?_⟩
  · exact (wordKept e d3 (k:=1856) (by decide) (by decide) (by decide)).trans
      ((wordKept e d2 (k:=1856) (by decide) (by decide) (by decide)).trans (by
        change (t.mem.writeSize .q (t.regs.rsp+320) t.regs.rdx).readSize .q (spot s 1856) = _
        rw [a,read_write_word,h.amount]))
  · intro i lo hi
    exact (d3.kept e.stack (by decide) (by omega) (by omega)).trans
      ((d2.kept e.stack (by decide) (by omega) (by omega)).trans
       (d1.kept e.stack (by decide) (by omega) (by omega)))

end Quic.InitialDerive.X86_64
