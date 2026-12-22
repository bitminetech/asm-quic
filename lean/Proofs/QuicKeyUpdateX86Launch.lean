import Proofs.QuicKeyUpdateX86Begin
namespace Quic.KeyUpdate.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.KeyUpdate.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {base : Val} {s t u v : Cpu} {a : Val} {os : OS}

variable {x y : Cpu} {d : Side} {ra : Nat}


open Quic.ExpandLabel (collect)
open Quic.Copy.X86_64 (Executes)
variable {src : Val} {i k : Nat}

def index : Side → Val
  | .client => 0
  | .server => 1

structure Start (base : Val) (s t : Cpu) (d : Side) : Prop extends Resident base s t where
  pc : t.rip = base+174
  sp : t.regs.rsp = work s
  space : t.regs.r12 = s.regs.rbx+1336
  count : t.regs.r13 = index d

structure Launched (base : Val) (s t : Cpu) (d : Side) : Prop extends ReadyExpand base s t d 229 where
  space : t.regs.r12 = s.regs.rbx+1336
  count : t.regs.r13 = index d
  secret : t.mem.readSize .q (work s) = slot (pointers base s) d

def addrLog (base : Val) : List Event :=
  [⟨base+174,3,[]⟩,
   ⟨base+177,4,[]⟩,
   ⟨base+181,8,[]⟩]

theorem addrPath (e : Entry base s) (h : Start base s t d) :
    ∃ u, Path base t (addrLog base) u ∧ Resident base s u ∧ u.rip = base+189 ∧
      u.regs.rsp = work s ∧ u.regs.rax = slot (pointers base s) d ∧
      u.regs.r12 = s.regs.rbx+1336 ∧ u.regs.r13 = index d ∧ u.mem = t.mem := by
  have r := h.toResident
  have pc := h.pc
  have p174 := single174 (s:=t) (r.image e) pc r.live
  let v174 := op174 t
  have pc177 : v174.rip = base+177 := by
    change t.rip+3 = _
    rw [pc,BitVec.add_assoc];rfl
  have p177 := single177 (s:=v174) (r.image e) pc177 r.live
  let v177 := op177 v174
  have pc181 : v177.rip = base+181 := by
    change v174.rip+4 = _
    rw [pc177,BitVec.add_assoc];rfl
  have p181 := single181 (s:=v177) (r.image e) pc181 r.live
  let v181 := op181 v177
  have pc189 : v181.rip = base+189 := by
    change v177.rip+8 = _
    rw [pc181,BitVec.add_assoc];rfl
  refine ⟨v181,p174.trans (p177.trans (p181)),⟨r.live,r.df,r.stack,r.owner,r.frame⟩,pc189,h.sp,?_,h.space,h.count,rfl⟩
  change t.regs.rbx + (t.regs.r13 <<< 5) + 1832 = _
  rw [r.owner,h.count,BitVec.add_assoc]
  cases d <;> rfl

def labelLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+189,4,[(.write,work s,8)]⟩,
   ⟨base+193,3,[]⟩,
   ⟨base+196,7,[]⟩,
   ⟨base+203,5,[]⟩]

theorem setLabel (e : Entry base s) (r : Resident base s t) (pc : t.rip = base+196) :
    ∃ u, Path base t [⟨base+196,7,[]⟩,⟨base+203,5,[]⟩] u ∧ Resident base s u ∧
      u.rip = base+208 ∧ u.regs.rsp = t.regs.rsp ∧ u.regs.rdi = t.regs.rdi ∧
      u.regs.rsi = base+17983 ∧ u.regs.rdx = 7 ∧ u.regs.r12 = t.regs.r12 ∧
      u.regs.r13 = t.regs.r13 ∧ u.mem = t.mem := by
  have p := single196 (s:=t) (r.image e) pc r.live
  have at203 : t.rip+7 = base+203 := by rw [pc,BitVec.add_assoc];rfl
  have addr : t.rip+7+17780 = base+17983 := by rw [at203,BitVec.add_assoc];rfl
  generalize h : t.rip+7+17780 = ptr at addr
  unfold op196 at p
  rw [h] at p
  let v := {t with regs := {t.regs with rsi := ptr}, rip := t.rip+7}
  have code := r.image e
  have q := single203 (s:=v) code at203 r.live
  have at208 : v.rip+5 = base+208 := by
    change t.rip+7+5 = _
    rw [at203,BitVec.add_assoc];rfl
  exact ⟨op203 v,p.trans q,⟨r.live,r.df,r.stack,r.owner,r.frame⟩,at208,rfl,rfl,addr,rfl,rfl,rfl,rfl⟩

theorem labelPath (e : Entry base s) (r : Resident base s t) (pc : t.rip = base+189)
    (sp : t.regs.rsp = work s) (arg : t.regs.rax = slot (pointers base s) d) :
    ∃ u, Path base t (labelLog base s) u ∧ Resident base s u ∧ u.rip = base+208 ∧
      u.regs.rsp = work s ∧ u.regs.rdi = slot (pointers base s) d ∧ u.regs.rsi = base+17983 ∧
      u.regs.rdx = 7 ∧ u.regs.r12 = t.regs.r12 ∧ u.regs.r13 = t.regs.r13 ∧
      u.mem.readSize .q (work s) = slot (pointers base s) d ∧ Outside (bottom s) 1856 t.mem.read u.mem.read := by
  have p189 := single189 (s:=t) (r.image e) pc r.live
  have a189 : t.regs.rsp = work s := sp
  rw [a189] at p189
  let v189 := op189 t
  have pc193 : v189.rip = base+193 := by
    change t.rip+4 = _
    rw [pc,BitVec.add_assoc];rfl
  have mem : v189.mem = t.mem.writeSize .q (spillAddress s 17) t.regs.rax := by
    change t.mem.writeSize .q t.regs.rsp t.regs.rax = _
    rw [sp];rfl
  have r1 := r.store e (n:=17) (by decide) (by decide) _ mem r.live r.df r.owner
  have p193 := single193 (s:=v189) (r1.image e) pc193 r1.live
  let v193 := op193 v189
  have pc196 : v193.rip = base+196 := by
    change v189.rip+3 = _
    rw [pc193,BitVec.add_assoc];rfl
  have r2 : Resident base s v193 := ⟨r1.live,r1.df,r1.stack,r1.owner,r1.frame⟩
  obtain ⟨u,path,ru,pcu,spu,di,si,dx,space,cnt,stable⟩ := setLabel e r2 pc196
  refine ⟨u,p189.trans (p193.trans path),ru,pcu,spu.trans sp,di.trans arg,si,dx,space,cnt,?_,?_⟩
  · rw [stable]
    change v189.mem.readSize .q (spillAddress s 17) = _
    rw [mem,read_write_word,arg]
  · rw [stable]
    exact storeOutside e (n:=17) (by decide) (by decide) mem

def issueLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+208,2,[]⟩,
   ⟨base+210,3,[]⟩,
   ⟨base+213,6,[]⟩,
   ⟨base+219,5,[]⟩] ++ [⟨base+224,5,[(.write,work s-8,8)]⟩]

theorem issuePath (e : Entry base s) (r : Resident base s t) (pc : t.rip = base+208)
    (sp : t.regs.rsp = work s) (arg : t.regs.rdi = slot (pointers base s) d)
    (ku : t.regs.rsi = base+17983) (len : t.regs.rdx = 7) (space : t.regs.r12 = s.regs.rbx+1336)
    (cnt : t.regs.r13 = index d) (secret : t.mem.readSize .q (work s) = slot (pointers base s) d) :
    ∃ u, Path base t (issueLog base s) u ∧ Launched base s u d ∧
      Outside (bottom s) 1856 t.mem.read u.mem.read := by
  have p208 := single208 (s:=t) (r.image e) pc r.live
  let v208 := op208 t
  have pc210 : v208.rip = base+210 := by
    change t.rip+2 = _
    rw [pc,BitVec.add_assoc];rfl
  have p210 := single210 (s:=v208) (r.image e) pc210 r.live
  let v210 := op210 v208
  have pc213 : v210.rip = base+213 := by
    change v208.rip+3 = _
    rw [pc210,BitVec.add_assoc];rfl
  have p213 := single213 (s:=v210) (r.image e) pc213 r.live
  let v213 := op213 v210
  have pc219 : v213.rip = base+219 := by
    change v210.rip+6 = _
    rw [pc213,BitVec.add_assoc];rfl
  have p219 := single219 (s:=v213) (r.image e) pc219 r.live
  let v219 := op219 v213
  have pc224 : v219.rip = base+224 := by
    change v213.rip+5 = _
    rw [pc219,BitVec.add_assoc];rfl
  have rr : Resident base s v219 := ⟨r.live,r.df,r.stack,r.owner,r.frame⟩
  have edge := call224 e rr pc224 sp
  let u := pushReturn base s v219 (expandPC base) 229
  refine ⟨u,(p208.trans (p210.trans (p213.trans (p219)))).trans edge,⟨⟨pushed rr e (expandPC base) 229 (by decide),rfl,?_⟩,
    space,cnt,?_⟩,pushedOutside e v219 (expandPC base) 229⟩
  · change Quic.ExpandLabel.Args.mk t.regs.rdi t.regs.rsi t.regs.rdx 0 0 32 (t.regs.rsp+32) = _
    rw [arg,ku,len,sp];rfl
  · change (t.mem.writeSize .q (spillAddress s 18) (base+229)).readSize .q (spillAddress s 17) = _
    rw [read_other_word e _ _ (by decide) (by decide) (by decide)]
    exact secret

def launchLog (base : Val) (s : Cpu) := addrLog base ++ labelLog base s ++ issueLog base s

theorem launch (e : Entry base s) (h : Start base s t d) :
    ∃ u, Path base t (launchLog base s) u ∧ Launched base s u d ∧
      Outside (bottom s) 1856 t.mem.read u.mem.read := by
  obtain ⟨a,first,r,pc,sp,arg,space,cnt,mem⟩ := addrPath e h
  obtain ⟨b,mid,rb,pcb,spb,sec,ku,len,space',cnt',secret,out⟩ := labelPath e r pc sp arg
  obtain ⟨u,last,done,free⟩ := issuePath e rb pcb spb sec ku len (space'.trans space) (cnt'.trans cnt) secret
  rw [mem] at out
  exact ⟨u,(first.trans mid).trans last,done,out.trans free⟩

end Quic.KeyUpdate.X86_64
