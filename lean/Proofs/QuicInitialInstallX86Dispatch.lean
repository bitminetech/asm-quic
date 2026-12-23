import Proofs.QuicExpandLabelX86If
import Proofs.QuicInitialInstallX86Scratch
namespace Quic.InitialInstall.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InitialInstall.Registered
open Quic.HkdfExtract (atByte within inside plus Delta)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}


open Quic.InstallKeys (Direction)
open Quic.InstallKeys.X86_64 (wordRead)
variable {d : Direction} {done : List UInt8}


structure Aligned (base : Val) (s t : Cpu) (done : List UInt8) (d : Direction) (off : Nat) : Prop
    extends Held base s t done where
  pc : t.rip = base + BitVec.ofNat 64 off
  sp : t.regs.rsp = spot s 1936
  fromAddr : t.regs.rsi = source base s d
  dest : t.regs.rdi = target base s d
  amount : t.regs.rdx = 48

def rxAlignLog (base : Val) : List Event :=
  [⟨base+72,3,[]⟩,⟨base+75,3,[]⟩,⟨base+78,3,[]⟩,⟨base+81,2,[]⟩]

theorem rxAlign (h : Aligned base s t done d 72) (e : Entry os base s)
    (aligned : Quic.SendVN.alignedPair (target base s d) (source base s d)) :
    ∃ u, Path base t (rxAlignLog base) u ∧ Aligned base s u done d 83 ∧ u.mem = t.mem := by
  have code := h.stable.code e
  have pc72 : t.rip = base+72 := h.pc
  have p72 := single72 (s:=t) code pc72 h.live
  let z75 := op72 t
  have pc75 : z75.rip = base+75 := by
    change t.rip+3 = _
    rw [pc72,BitVec.add_assoc];rfl
  have p75 := single75 (s:=z75) code pc75 h.live
  let z78 := op75 z75
  have pc78 : z78.rip = base+78 := by
    change z75.rip+3 = _
    rw [pc75,BitVec.add_assoc];rfl
  have p78 := single78 (s:=z78) code pc78 h.live
  let z81 := op78 z78
  have pc81 : z81.rip = base+81 := by
    change z78.rip+3 = _
    rw [pc78,BitVec.add_assoc];rfl
  have p81 := single81 (s:=z81) code pc81 h.live
  have al : Quic.SendVN.alignedPair t.regs.rdi t.regs.rsi := by
    rw [h.dest,h.fromAddr]
    exact aligned
  have no : Cc.ne.eval z81.flags = false := by
    change Cc.ne.eval (Flags.logic .b ((t.regs.rdi ||| t.regs.rsi) &&& 7)
      z78.undefBit.1 z78.flags) = _
    rw [Quic.ExpandLabel.X86_64.flagEq,decide_eq_true al];rfl
  unfold op81 at p81
  rw [no,if_neg (by decide)] at p81
  have pc83 : z81.rip+2 = base+83 := by rw [pc81,BitVec.add_assoc];rfl
  exact ⟨{z81 with rip := z81.rip+2#64},p72.trans (p75.trans (p78.trans p81)),
    ⟨⟨h.data,h.live,h.df,h.stable,h.conn,h.space,h.client,h.server⟩,pc83,h.sp,h.fromAddr,h.dest,h.amount⟩,rfl⟩

def rxStoreLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+83,8,[(.write,spot s 2064,8)]⟩,⟨base+91,4,[]⟩,
   ⟨base+95,8,[(.write,spot s 2072,8)]⟩,⟨base+103,8,[]⟩,
   ⟨base+111,5,[(.write,spot s 1936-8,8)]⟩]

theorem Aligned.rxPush (h : Aligned base s t done d 83) (e : Entry os base s) (len : done.length ≤ 96)
    (can : canonical (copyPC base) = true) :
    ∃ u, Path base t (rxStoreLog base s) u ∧ ForCopy base s u done d 116 := by
  have pc83 : t.rip = base+83 := h.pc
  have a : t.regs.rsp+128 = spot s 2064 := by rw [h.sp];exact plus _ 1936 128
  have b : t.regs.rsp+136 = spot s 2072 := by rw [h.sp];exact plus _ 1936 136
  have code := h.stable.code e
  have d1 := stored t.mem s e t.regs.rdx (i:=2064) (by decide)
  rw [← a] at d1
  obtain ⟨r1,g1⟩ := scratch e h.toHeld len d1 (by decide) (by decide)
  have code1 := r1.code e
  have p83 := single83 (s:=t) code pc83 h.live
  let z91 := op83 t
  have pc91 : z91.rip = base+91 := by
    change t.rip+8 = _
    rw [pc83,BitVec.add_assoc];rfl
  have p91 := single91 (s:=z91) code1 pc91 h.live
  let z95 := op91 z91
  have pc95 : z95.rip = base+95 := by
    change z91.rip+4 = _
    rw [pc91,BitVec.add_assoc];rfl
  have p95 := single95 (s:=z95) code1 pc95 h.live
  let z103 := op95 z95
  have pc103 : z103.rip = base+103 := by
    change z95.rip+8 = _
    rw [pc95,BitVec.add_assoc];rfl
  have d2 := stored z95.mem s e z95.regs.rcx (i:=2072) (by decide)
  have b' : z95.regs.rsp+136 = spot s 2072 := b
  rw [← b'] at d2
  have h1 : Held base s z95 done := ⟨g1,h.live,h.df,r1,h.conn,h.space,h.client,h.server⟩
  obtain ⟨r2,g2⟩ := scratch e h1 len d2 (by decide) (by decide)
  have code2 := r2.code e
  have p103 := single103 (s:=z103) code2 pc103 h.live
  let z111 := op103 z103
  have pc111 : z111.rip = base+111 := by
    change z103.rip+8 = _
    rw [pc103,BitVec.add_assoc];rfl
  have q := call111 (s:=s) (t:=z111) code2 pc111 h.live h.sp can
  have d3 := stored z111.mem s e (base+116) (i:=1928) (by decide)
  have h2 : Held base s z111 done := ⟨g2,h.live,h.df,r2,h.conn,h.space,h.client,h.server⟩
  obtain ⟨r3,g3⟩ := scratch e h2 len d3 (by decide) (by decide)
  rw [a] at p83
  rw [b'] at p95
  refine ⟨invoke s z111 (copyPC base) (base+116),p83.trans (p91.trans (p95.trans (p103.trans q))),
    ⟨g3,h.live,h.df,r3,h.conn,h.space,h.client,h.server⟩,rfl,rfl,h.fromAddr,h.dest,a,?_,read_write_word _ _ _⟩
  · exact (wordKept e d3 (k:=2064) (by decide) (by decide) (by decide)).trans
      ((wordKept e d2 (k:=2064) (by decide) (by decide) (by decide)).trans (by
        change (t.mem.writeSize .q (t.regs.rsp+128) t.regs.rdx).readSize .q (spot s 2064) = _
        rw [a,read_write_word,h.amount]))

def txAlignLog (base : Val) : List Event :=
  [⟨base+167,3,[]⟩,⟨base+170,3,[]⟩,⟨base+173,3,[]⟩,⟨base+176,2,[]⟩]

theorem txAlign (h : Aligned base s t done d 167) (e : Entry os base s)
    (aligned : Quic.SendVN.alignedPair (target base s d) (source base s d)) :
    ∃ u, Path base t (txAlignLog base) u ∧ Aligned base s u done d 178 ∧ u.mem = t.mem := by
  have code := h.stable.code e
  have pc167 : t.rip = base+167 := h.pc
  have p167 := single167 (s:=t) code pc167 h.live
  let z170 := op167 t
  have pc170 : z170.rip = base+170 := by
    change t.rip+3 = _
    rw [pc167,BitVec.add_assoc];rfl
  have p170 := single170 (s:=z170) code pc170 h.live
  let z173 := op170 z170
  have pc173 : z173.rip = base+173 := by
    change z170.rip+3 = _
    rw [pc170,BitVec.add_assoc];rfl
  have p173 := single173 (s:=z173) code pc173 h.live
  let z176 := op173 z173
  have pc176 : z176.rip = base+176 := by
    change z173.rip+3 = _
    rw [pc173,BitVec.add_assoc];rfl
  have p176 := single176 (s:=z176) code pc176 h.live
  have al : Quic.SendVN.alignedPair t.regs.rdi t.regs.rsi := by
    rw [h.dest,h.fromAddr]
    exact aligned
  have no : Cc.ne.eval z176.flags = false := by
    change Cc.ne.eval (Flags.logic .b ((t.regs.rdi ||| t.regs.rsi) &&& 7)
      z173.undefBit.1 z173.flags) = _
    rw [Quic.ExpandLabel.X86_64.flagEq,decide_eq_true al];rfl
  unfold op176 at p176
  rw [no,if_neg (by decide)] at p176
  have pc178 : z176.rip+2 = base+178 := by rw [pc176,BitVec.add_assoc];rfl
  exact ⟨{z176 with rip := z176.rip+2#64},p167.trans (p170.trans (p173.trans p176)),
    ⟨⟨h.data,h.live,h.df,h.stable,h.conn,h.space,h.client,h.server⟩,pc178,h.sp,h.fromAddr,h.dest,h.amount⟩,rfl⟩

def txStoreLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+178,8,[(.write,spot s 2064,8)]⟩,⟨base+186,4,[]⟩,
   ⟨base+190,8,[(.write,spot s 2072,8)]⟩,⟨base+198,8,[]⟩,
   ⟨base+206,5,[(.write,spot s 1936-8,8)]⟩]

theorem Aligned.txPush (h : Aligned base s t done d 178) (e : Entry os base s) (len : done.length ≤ 96)
    (can : canonical (copyPC base) = true) :
    ∃ u, Path base t (txStoreLog base s) u ∧ ForCopy base s u done d 211 := by
  have pc178 : t.rip = base+178 := h.pc
  have a : t.regs.rsp+128 = spot s 2064 := by rw [h.sp];exact plus _ 1936 128
  have b : t.regs.rsp+136 = spot s 2072 := by rw [h.sp];exact plus _ 1936 136
  have code := h.stable.code e
  have d1 := stored t.mem s e t.regs.rdx (i:=2064) (by decide)
  rw [← a] at d1
  obtain ⟨r1,g1⟩ := scratch e h.toHeld len d1 (by decide) (by decide)
  have code1 := r1.code e
  have p178 := single178 (s:=t) code pc178 h.live
  let z186 := op178 t
  have pc186 : z186.rip = base+186 := by
    change t.rip+8 = _
    rw [pc178,BitVec.add_assoc];rfl
  have p186 := single186 (s:=z186) code1 pc186 h.live
  let z190 := op186 z186
  have pc190 : z190.rip = base+190 := by
    change z186.rip+4 = _
    rw [pc186,BitVec.add_assoc];rfl
  have p190 := single190 (s:=z190) code1 pc190 h.live
  let z198 := op190 z190
  have pc198 : z198.rip = base+198 := by
    change z190.rip+8 = _
    rw [pc190,BitVec.add_assoc];rfl
  have d2 := stored z190.mem s e z190.regs.rcx (i:=2072) (by decide)
  have b' : z190.regs.rsp+136 = spot s 2072 := b
  rw [← b'] at d2
  have h1 : Held base s z190 done := ⟨g1,h.live,h.df,r1,h.conn,h.space,h.client,h.server⟩
  obtain ⟨r2,g2⟩ := scratch e h1 len d2 (by decide) (by decide)
  have code2 := r2.code e
  have p198 := single198 (s:=z198) code2 pc198 h.live
  let z206 := op198 z198
  have pc206 : z206.rip = base+206 := by
    change z198.rip+8 = _
    rw [pc198,BitVec.add_assoc];rfl
  have q := call206 (s:=s) (t:=z206) code2 pc206 h.live h.sp can
  have d3 := stored z206.mem s e (base+211) (i:=1928) (by decide)
  have h2 : Held base s z206 done := ⟨g2,h.live,h.df,r2,h.conn,h.space,h.client,h.server⟩
  obtain ⟨r3,g3⟩ := scratch e h2 len d3 (by decide) (by decide)
  rw [a] at p178
  rw [b'] at p190
  refine ⟨invoke s z206 (copyPC base) (base+211),p178.trans (p186.trans (p190.trans (p198.trans q))),
    ⟨g3,h.live,h.df,r3,h.conn,h.space,h.client,h.server⟩,rfl,rfl,h.fromAddr,h.dest,a,?_,read_write_word _ _ _⟩
  · exact (wordKept e d3 (k:=2064) (by decide) (by decide) (by decide)).trans
      ((wordKept e d2 (k:=2064) (by decide) (by decide) (by decide)).trans (by
        change (t.mem.writeSize .q (t.regs.rsp+128) t.regs.rdx).readSize .q (spot s 2064) = _
        rw [a,read_write_word,h.amount]))

end Quic.InitialInstall.X86_64
