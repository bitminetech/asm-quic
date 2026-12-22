import Proofs.QuicSendVNX86Local
namespace Quic.SendVN.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.SendVN.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}

def requestLog (base sp : Val) (p : Pointers) : List Event :=
  saveLog base sp 6 ++ [⟨base+10,4,[]⟩,⟨base+14,3,[]⟩,
    ⟨base+17,3,[]⟩,
    ⟨base+20,4,[(.read,p.header+8,8)]⟩,
    ⟨base+24,4,[(.read,p.header+24,8)]⟩,
    ⟨base+28,4,[]⟩,
    ⟨base+32,4,[]⟩,
    ⟨base+36,4,[]⟩,
    ⟨base+40,5,[]⟩,
    ⟨base+45,5,[(.write,sp-88,8)]⟩,
    ⟨base+50,5,[(.write,sp-80,8)]⟩,
    ⟨base+55,4,[(.read,p.scratch+8,8)]⟩,
    ⟨base+59,5,[]⟩,
    ⟨base+64,5,[]⟩,⟨base+69,5,[(.write,sp-144,8)]⟩]

structure Prepared (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = actionPC base
  live : t.ms = none
  df : t.flags.df = false
  sp : t.regs.rsp = spillAddress s 18
  bp : t.regs.rbp = s.regs.rdi
  event : t.regs.r12 = s.regs.rsi
  size : t.regs.r13 = BitVec.ofNat 64 (packetSize (data s).d (data s).s)
  scratch : t.regs.r14 = s.regs.r14
  node : t.regs.r15 = s.regs.r15
  list : t.regs.rdi = (data s).actions
  src : t.regs.rsi = spillAddress s 11
  dst : t.regs.rdx = spillAddress s 9
  localMem : Local s t.mem
  ret : t.mem.readSize .q (spillAddress s 18) = base+74
  kind : t.mem.readSize .q (spillAddress s 11) = 1
  amount : t.mem.readSize .q (spillAddress s 10) = BitVec.ofNat 64 (actionSize (data s).d (data s).s)

structure Pending (base : Val) (s t : Cpu) (off : Nat) : Prop where
  pc : t.rip = base+BitVec.ofNat 64 off
  live : t.ms = none
  df : t.flags.df = false
  sp : t.regs.rsp = s.regs.rsp-136
  bp : t.regs.rbp = s.regs.rdi
  event : t.regs.r12 = s.regs.rsi
  scratch : t.regs.r14 = s.regs.r14
  node : t.regs.r15 = s.regs.r15
  localMem : Local s t.mem

def lengthLog (base h : Val) : List Event :=
  [⟨base+14,3,[]⟩,⟨base+17,3,[]⟩,⟨base+20,4,[(.read,h+8,8)]⟩,
    ⟨base+24,4,[(.read,h+24,8)]⟩,⟨base+28,4,[]⟩,⟨base+32,4,[]⟩]

theorem lengths (e : Entry os base s) (pc14 : t.rip = base+14)
    (live : t.ms = none) (df : t.flags.df = false) (sp : t.regs.rsp = s.regs.rsp-136)
    (hd : t.regs.rdi = s.regs.rdi) (ev : t.regs.rsi = s.regs.rsi)
    (sc : t.regs.r14 = s.regs.r14) (node : t.regs.r15 = s.regs.r15) (l : Local s t.mem) :
    ∃ u, Path base t (lengthLog base s.regs.rdi) u ∧ Pending base s u 36 ∧
      u.regs.r13 = BitVec.ofNat 64 (packetSize (data s).d (data s).s) ∧
      u.regs.rsi &&& (-8) = BitVec.ofNat 64 (actionSize (data s).d (data s).s) := by
  let z14 := t
  have p14 := single14 (s:=z14) (l.stable.code e) pc14 live
  let z17 := op14 z14
  have pc17 : z17.rip = base+17 := by
    change z14.rip+3 = _
    rw [pc14,BitVec.add_assoc];rfl
  have p17 := single17 (s:=z17) (l.stable.code e) pc17 live
  let z20 := op17 z17
  have pc20 : z20.rip = base+20 := by
    change z17.rip+3 = _
    rw [pc17,BitVec.add_assoc];rfl
  have p20 := single20 (s:=z20) (l.stable.code e) pc20 live
  let z24 := op20 z20
  have pc24 : z24.rip = base+24 := by
    change z20.rip+4 = _
    rw [pc20,BitVec.add_assoc];rfl
  have p24 := single24 (s:=z24) (l.stable.code e) pc24 live
  let z28 := op24 z24
  have pc28 : z28.rip = base+28 := by
    change z24.rip+4 = _
    rw [pc24,BitVec.add_assoc];rfl
  have p28 := single28 (s:=z28) (l.stable.code e) pc28 live
  let z32 := op28 z28
  have pc32 : z32.rip = base+32 := by
    change z28.rip+4 = _
    rw [pc28,BitVec.add_assoc];rfl
  have p32 := single32 (s:=z32) (l.stable.code e) pc32 live
  let z36 := op32 z32
  have pc36 : z36.rip = base+36 := by
    change z32.rip+4 = _
    rw [pc32,BitVec.add_assoc];rfl
  have path := p14.trans (p17.trans (p20.trans (p24.trans (p28.trans p32))))
  change Path base t (lengthLog base t.regs.rdi) z36 at path
  rw [hd] at path
  refine ⟨z36,path,⟨pc36,live,df,sp,hd,ev,sc,node,l⟩,?_,?_⟩
  · change t.mem.readSize .q (offset t.regs.rdi 8) + t.mem.readSize .q (offset t.regs.rdi 24) + 11 = _
    rw [hd,l.header e 8 (by decide),l.header e 24 (by decide)]
    exact packetWord _ _
  · change (t.mem.readSize .q (offset t.regs.rdi 8) + t.mem.readSize .q (offset t.regs.rdi 24) + 11 + 71) &&& (-8) = _
    rw [hd,l.header e 8 (by decide),l.header e 24 (by decide)]
    exact sizeWord _ _

def storeLog (base sp : Val) : List Event :=
  [⟨base+36,4,[]⟩,⟨base+40,5,[]⟩,⟨base+45,5,[(.write,sp-88,8)]⟩,
    ⟨base+50,5,[(.write,sp-80,8)]⟩]

theorem stores (e : Entry os base s) (h : Pending base s t 36)
    (amount : t.regs.rsi &&& (-8) = BitVec.ofNat 64 (actionSize (data s).d (data s).s)) :
    ∃ u, Path base t (storeLog base s.regs.rsp) u ∧ Pending base s u 55 ∧
      u.regs.r13 = t.regs.r13 ∧ u.mem.readSize .q (spillAddress s 11) = 1 ∧
      u.mem.readSize .q (spillAddress s 10) = BitVec.ofNat 64 (actionSize (data s).d (data s).s) := by
  let z36 := t
  have l := h.localMem
  have pc36 : z36.rip = base+36 := h.pc
  have sp := h.sp
  have p36 := single36 (s:=z36) (l.stable.code e) pc36 h.live
  let z40 := op36 z36
  have pc40 : z40.rip = base+40 := by
    change z36.rip+4 = _
    rw [pc36,BitVec.add_assoc];rfl
  have p40 := single40 (s:=z40) (l.stable.code e) pc40 h.live
  let z45 := op40 z40
  have pc45 : z45.rip = base+45 := by
    change z40.rip+5 = _
    rw [pc40,BitVec.add_assoc];rfl
  have p45 := single45 (s:=z45) (l.stable.code e) pc45 h.live
  let z50 := op45 z45
  have pc50 : z50.rip = base+50 := by
    change z45.rip+5 = _
    rw [pc45,BitVec.add_assoc];rfl
  have m1 : z50.mem = t.mem.writeSize .q (spillAddress s 11) 1 := by
    change t.mem.writeSize .q (t.regs.rsp+48) 1 = _
    rw [sp,show s.regs.rsp-136+48 = spillAddress s 11 by unfold spillAddress;bv_omega]
  have l1 : Local s z50.mem := by rw [m1];exact l.write e (by decide) (by decide) _
  change Path base z45 [⟨base+45,5,[(.write,t.regs.rsp+48,8)]⟩] z50 at p45
  rw [sp,show s.regs.rsp-136+48 = s.regs.rsp-88 by bv_omega] at p45
  have p50 := single50 (s:=z50) (l1.stable.code e) pc50 h.live
  let z55 := op50 z50
  have pc55 : z55.rip = base+55 := by
    change z50.rip+5 = _
    rw [pc50,BitVec.add_assoc];rfl
  have m2 : z55.mem = z50.mem.writeSize .q (spillAddress s 10) (BitVec.ofNat 64 (actionSize (data s).d (data s).s)) := by
    change z50.mem.writeSize .q (t.regs.rsp+56) z50.regs.rsi = _
    rw [sp,show s.regs.rsp-136+56 = spillAddress s 10 by unfold spillAddress;bv_omega];exact congrArg (z50.mem.writeSize .q (spillAddress s 10)) amount
  have l2 : Local s z55.mem := by rw [m2];exact l1.write e (by decide) (by decide) _
  change Path base z50 [⟨base+50,5,[(.write,t.regs.rsp+56,8)]⟩] z55 at p50
  rw [sp,show s.regs.rsp-136+56 = s.regs.rsp-80 by bv_omega] at p50
  refine ⟨z55,p36.trans (p40.trans (p45.trans p50)),
    ⟨pc55,h.live,h.df,sp,h.bp,h.event,h.scratch,h.node,l2⟩,rfl,?_,?_⟩
  · rw [m2,read_other_word e _ _ (by decide) (by decide) (by decide),m1,read_write_word]
  · rw [m2,read_write_word]

def callLog (base sp sc : Val) : List Event :=
  [⟨base+55,4,[(.read,sc+8,8)]⟩,⟨base+59,5,[]⟩,
    ⟨base+64,5,[]⟩,⟨base+69,5,[(.write,sp-144,8)]⟩]

theorem enterAction (e : Entry os base s) (h : Pending base s t 55)
    (size : t.regs.r13 = BitVec.ofNat 64 (packetSize (data s).d (data s).s))
    (kind : t.mem.readSize .q (spillAddress s 11) = 1)
    (amount : t.mem.readSize .q (spillAddress s 10) = BitVec.ofNat 64 (actionSize (data s).d (data s).s)) :
    ∃ u, Path base t (callLog base s.regs.rsp s.regs.r14) u ∧ Prepared base s u := by
  let z55 := t
  have l2 := h.localMem
  have pc55 : z55.rip = base+55 := h.pc
  have sp := h.sp
  have p55 := single55 (s:=z55) (l2.stable.code e) pc55 h.live
  let z59 := op55 z55
  have pc59 : z59.rip = base+59 := by
    change z55.rip+4 = _
    rw [pc55,BitVec.add_assoc];rfl
  have p59 := single59 (s:=z59) (l2.stable.code e) pc59 h.live
  let z64 := op59 z59
  have pc64 : z64.rip = base+64 := by
    change z59.rip+5 = _
    rw [pc59,BitVec.add_assoc];rfl
  have p64 := single64 (s:=z64) (l2.stable.code e) pc64 h.live
  let z69 := op64 z64
  have pc69 : z69.rip = base+69 := by
    change z64.rip+5 = _
    rw [pc64,BitVec.add_assoc];rfl
  have ret : z69.rip+5#64 = base+74 := by rw [pc69,BitVec.add_assoc];rfl
  have can : canonical (actionPC base) = true := by
    simpa [offset] using (e.actionCode 0 (by decide)).2.2
  have st : z69.regs.rsp-8 = spillAddress s 18 := by
    change t.regs.rsp-8 = _
    rw [sp,BitVec.sub_sub];rfl
  let out := {z69 with regs := {z69.regs with rsp := spillAddress s 18}, rip := actionPC base, mem := z69.mem.writeSize .q (spillAddress s 18) (base+74)}
  have target : z69.rip+5#64+(-54122) = actionPC base := by
    rw [ret,BitVec.add_assoc,actionPC,BitVec.sub_eq_add_neg];rfl
  have exec : step ⟨.call (.rel (-54122)),5⟩ z69 = out := by
    rw [call_effect z69 _ h.live (by rw [target];exact can),target,ret]
    simp only [Cpu.push,Cpu.setRip,Cpu.writeMem,Cpu.setReg,Regs.set,Regs.get]
    rw [show z69.regs.rsp-BitVec.ofNat 64 Size.q.bytes = spillAddress s 18 from st]
    rfl
  have jump := one (s:=z69) (off:=69) (l2.stable.code e) (by decide +kernel) pc69 h.live dec69 exec
  unfold observe at jump
  rw [pc69,st] at jump
  have path := p55.trans (p59.trans (p64.trans jump))
  change Path base t (callLog base s.regs.rsp t.regs.r14) out at path
  rw [h.scratch] at path
  refine ⟨out,path,rfl,h.live,h.df,rfl,h.bp,h.event,size,h.scratch,h.node,?_,?_,?_,
    l2.write e (by decide) (by decide) _,read_write_word _ _ _,?_,?_⟩
  · change t.mem.readSize .q (t.regs.r14+8) = _
    rw [h.scratch,l2.actions e]
  · change t.regs.rsp+48 = _
    rw [sp];unfold spillAddress;bv_omega
  · change t.regs.rsp+64 = _
    rw [sp];unfold spillAddress;bv_omega
  · change (t.mem.writeSize .q (spillAddress s 18) (base+74)).readSize .q (spillAddress s 11) = _
    rw [read_other_word e _ _ (by decide) (by decide) (by decide),kind]
  · change (t.mem.writeSize .q (spillAddress s 18) (base+74)).readSize .q (spillAddress s 10) = _
    rw [read_other_word e _ _ (by decide) (by decide) (by decide),amount]

theorem requestPath (e : Entry os base s) :
    ∃ u, Path base s (requestLog base s.regs.rsp (pointers s)) u ∧ Prepared base s u := by
  let z14 := adjust s
  have pc14 : z14.rip = base+14 := by
    change s.rip+10+4 = _
    rw [e.pc,BitVec.add_assoc];rfl
  have sp : z14.regs.rsp = s.regs.rsp-136 := by
    change s.regs.rsp-48-88 = _
    rw [BitVec.sub_sub];rfl
  have l := initial e
  obtain ⟨v,p,h,sz,amt⟩ := lengths e pc14 e.running e.forward sp rfl rfl rfl rfl l
  obtain ⟨w,q,g,k,kind,amount⟩ := stores e h amt
  obtain ⟨u,r,out⟩ := enterAction e g (k.trans sz) kind amount
  exact ⟨u,(prefixPath e).trans (p.trans (q.trans r)),out⟩

end Quic.SendVN.X86_64
