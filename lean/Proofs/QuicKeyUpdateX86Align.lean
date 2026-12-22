import Proofs.QuicKeyUpdateX86Calls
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

structure Armed (base : Val) (s t : Cpu) (src : Val) (i k pcOff : Nat) : Prop extends Resident base s t where
  pc : t.rip = offset base pcOff
  sp : t.regs.rsp = work s
  fromAddr : t.regs.rsi = src
  dest : t.regs.rdi = field (pointers base s) i
  size : t.regs.rdx = BitVec.ofNat 64 k


def saveAlignLog (base : Val) (_s : Cpu) : List Event :=
  [⟨base+14,7,[]⟩,
   ⟨base+21,7,[]⟩,
   ⟨base+28,8,[]⟩,
   ⟨base+36,5,[]⟩] ++ [⟨base+41,3,[]⟩,
   ⟨base+44,3,[]⟩,
   ⟨base+47,3,[]⟩,
   ⟨base+50,2,[]⟩]

theorem saveBranch (e : Entry base s) (h : Armed base s t src i k 41)
    (g : Transfer base s src i k) :
    ∃ u, Path base t [⟨base+41,3,[]⟩,
   ⟨base+44,3,[]⟩,
   ⟨base+47,3,[]⟩,
   ⟨base+50,2,[]⟩] u ∧ Armed base s u src i k 52 ∧
      u.mem = t.mem ∧ u.regs.r12 = t.regs.r12 ∧ u.regs.r13 = t.regs.r13 := by
  have r := h.toResident
  have code := r.image e
  have live := r.live
  have pc : t.rip = base+41 := h.pc
  have al : Quic.SendVN.alignedPair t.regs.rdi t.regs.rsi := by
    rw [h.dest,h.fromAddr]
    exact g.aligned
  have p41 := single41 (s:=t) code pc live
  let v41 := op41 t
  have pc44 : v41.rip = base+44 := by
    change t.rip+3 = _
    rw [pc,BitVec.add_assoc];rfl
  have p44 := single44 (s:=v41) code pc44 live
  let v44 := op44 v41
  have pc47 : v44.rip = base+47 := by
    change v41.rip+3 = _
    rw [pc44,BitVec.add_assoc];rfl
  have p47 := single47 (s:=v44) code pc47 live
  let v47 := op47 v44
  have pc50 : v47.rip = base+50 := by
    change v44.rip+3 = _
    rw [pc47,BitVec.add_assoc];rfl
  have p50 := single50 (s:=v47) code pc50 live
  have no50 : Cc.ne.eval v47.flags = false := by
    change Cc.ne.eval (Flags.logic .b ((t.regs.rdi ||| t.regs.rsi) &&& 7) v44.undefBit.1 v44.flags) = _
    rw [Quic.ExpandLabel.X86_64.flagEq,decide_eq_true al];rfl
  unfold op50 at p50
  rw [no50,if_neg (by decide)] at p50
  let v50 := {v47 with rip := v47.rip+2#64}
  have pc52 : v50.rip = base+52 := by
    change v47.rip+2 = _
    rw [pc50,BitVec.add_assoc];rfl
  exact ⟨v50,p41.trans (p44.trans (p47.trans (p50))),⟨⟨live,r.df,r.stack,r.owner,r.frame⟩,pc52,h.sp,h.fromAddr,h.dest,h.size⟩,rfl,rfl,rfl⟩


theorem assign14 (e : Entry base s) (r : Resident base s t) (pc : t.rip = base+14) :
    ∃ u, Path base t [⟨base+14,7,[]⟩] u ∧ Resident base s u ∧ u.rip = base+21 ∧
      u.mem = t.mem ∧ u.regs.rsp = t.regs.rsp ∧ u.regs.r13 = t.regs.r13 ∧
      u.regs.r12 = t.regs.rbx+1336 ∧ u.regs.rdi = t.regs.rdi ∧ u.regs.rsi = t.regs.rsi := by
  have next : t.rip+7 = base+21 := by rw [pc,BitVec.add_assoc];rfl
  exact ⟨op14 t,single14 (s:=t) (r.image e) pc r.live,⟨r.live,r.df,r.stack,r.owner,r.frame⟩,next,
    rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem assign21 (e : Entry base s) (r : Resident base s t) (pc : t.rip = base+21) :
    ∃ u, Path base t [⟨base+21,7,[]⟩] u ∧ Resident base s u ∧ u.rip = base+28 ∧
      u.mem = t.mem ∧ u.regs.rsp = t.regs.rsp ∧ u.regs.r13 = t.regs.r13 ∧
      u.regs.rdi = t.regs.rbx+1944 ∧ u.regs.rsi = t.regs.rsi ∧ u.regs.r12 = t.regs.r12 := by
  have next : t.rip+7 = base+28 := by rw [pc,BitVec.add_assoc];rfl
  exact ⟨op21 t,single21 (s:=t) (r.image e) pc r.live,⟨r.live,r.df,r.stack,r.owner,r.frame⟩,next,
    rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem assign28 (e : Entry base s) (r : Resident base s t) (pc : t.rip = base+28) :
    ∃ u, Path base t [⟨base+28,8,[]⟩] u ∧ Resident base s u ∧ u.rip = base+36 ∧
      u.mem = t.mem ∧ u.regs.rsp = t.regs.rsp ∧ u.regs.r13 = t.regs.r13 ∧
      u.regs.rsi = t.regs.r12+272 ∧ u.regs.rdi = t.regs.rdi ∧ u.regs.r12 = t.regs.r12 := by
  have next : t.rip+8 = base+36 := by rw [pc,BitVec.add_assoc];rfl
  exact ⟨op28 t,single28 (s:=t) (r.image e) pc r.live,⟨r.live,r.df,r.stack,r.owner,r.frame⟩,next,
    rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem assign36 (e : Entry base s) (r : Resident base s t) (pc : t.rip = base+36) :
    ∃ u, Path base t [⟨base+36,5,[]⟩] u ∧ Resident base s u ∧ u.rip = base+41 ∧
      u.mem = t.mem ∧ u.regs.rsp = t.regs.rsp ∧ u.regs.r13 = t.regs.r13 ∧
      u.regs.rdx = 48 ∧ u.regs.rdi = t.regs.rdi ∧ u.regs.rsi = t.regs.rsi ∧ u.regs.r12 = t.regs.r12 := by
  have next : t.rip+5 = base+41 := by rw [pc,BitVec.add_assoc];rfl
  exact ⟨op36 t,single36 (s:=t) (r.image e) pc r.live,⟨r.live,r.df,r.stack,r.owner,r.frame⟩,next,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem saveAlign (e : Entry base s) (r : Resident base s t) (pc : t.rip = base+14) (sp : t.regs.rsp = work s) :
    ∃ u, Path base t (saveAlignLog base s) u ∧ Armed base s u (s.regs.rbx+1608) 1944 48 52 ∧
      u.mem = t.mem ∧ u.regs.r12 = s.regs.rbx+1336 ∧ u.regs.r13 = t.regs.r13 := by
  obtain ⟨v14,p14,r14,pc21,m14,sp14,idx14,r1214,rdi14,rsi14⟩ := assign14 e r pc
  obtain ⟨v21,p21,r21,pc28,m21,sp21,idx21,rdi21,rsi21,r1221⟩ := assign21 e r14 pc21
  obtain ⟨v28,p28,r28,pc36,m28,sp28,idx28,rsi28,rdi28,r1228⟩ := assign28 e r21 pc28
  obtain ⟨v36,p36,r36,pc41,m36,sp36,idx36,rdx36,rdi36,rsi36,r1236⟩ := assign36 e r28 pc36
  have srcEq : v36.regs.rsi = s.regs.rbx+1608 := by
    rw [rsi36,rsi28,r1221,r1214,r.owner,BitVec.add_assoc];rfl
  have dstEq : v36.regs.rdi = field (pointers base s) 1944 := by
    rw [rdi36,rdi28,rdi21,r14.owner];rfl
  have armed : Armed base s v36 (s.regs.rbx+1608) 1944 48 41 :=
    ⟨r36,pc41,by rw [sp36,sp28,sp21,sp14,sp],srcEq,dstEq,rdx36⟩
  obtain ⟨u,path,ready,mem,spaceEq,index⟩ := saveBranch e armed (saveTransfer e)
  have first : Path base t [⟨base+14,7,[]⟩,
   ⟨base+21,7,[]⟩,
   ⟨base+28,8,[]⟩,
   ⟨base+36,5,[]⟩] v36 := p14.trans (p21.trans (p28.trans (p36)))
  exact ⟨u,first.trans path,ready,by rw [mem,m36,m28,m21,m14],by rw [spaceEq,r1236,r1228,r1221,r1214,r.owner],
    index.trans (idx36.trans (idx28.trans (idx21.trans (idx14))))⟩

def moveAlignLog (base : Val) (_s : Cpu) : List Event :=
  [⟨base+96,8,[]⟩,
   ⟨base+104,7,[]⟩,
   ⟨base+111,5,[]⟩] ++ [⟨base+116,3,[]⟩,
   ⟨base+119,3,[]⟩,
   ⟨base+122,3,[]⟩,
   ⟨base+125,2,[]⟩]

theorem moveBranch (e : Entry base s) (h : Armed base s t src i k 116)
    (g : Transfer base s src i k) :
    ∃ u, Path base t [⟨base+116,3,[]⟩,
   ⟨base+119,3,[]⟩,
   ⟨base+122,3,[]⟩,
   ⟨base+125,2,[]⟩] u ∧ Armed base s u src i k 127 ∧
      u.mem = t.mem ∧ u.regs.r12 = t.regs.r12 ∧ u.regs.r13 = t.regs.r13 := by
  have r := h.toResident
  have code := r.image e
  have live := r.live
  have pc : t.rip = base+116 := h.pc
  have al : Quic.SendVN.alignedPair t.regs.rdi t.regs.rsi := by
    rw [h.dest,h.fromAddr]
    exact g.aligned
  have p116 := single116 (s:=t) code pc live
  let v116 := op116 t
  have pc119 : v116.rip = base+119 := by
    change t.rip+3 = _
    rw [pc,BitVec.add_assoc];rfl
  have p119 := single119 (s:=v116) code pc119 live
  let v119 := op119 v116
  have pc122 : v119.rip = base+122 := by
    change v116.rip+3 = _
    rw [pc119,BitVec.add_assoc];rfl
  have p122 := single122 (s:=v119) code pc122 live
  let v122 := op122 v119
  have pc125 : v122.rip = base+125 := by
    change v119.rip+3 = _
    rw [pc122,BitVec.add_assoc];rfl
  have p125 := single125 (s:=v122) code pc125 live
  have no125 : Cc.ne.eval v122.flags = false := by
    change Cc.ne.eval (Flags.logic .b ((t.regs.rdi ||| t.regs.rsi) &&& 7) v119.undefBit.1 v119.flags) = _
    rw [Quic.ExpandLabel.X86_64.flagEq,decide_eq_true al];rfl
  unfold op125 at p125
  rw [no125,if_neg (by decide)] at p125
  let v125 := {v122 with rip := v122.rip+2#64}
  have pc127 : v125.rip = base+127 := by
    change v122.rip+2 = _
    rw [pc125,BitVec.add_assoc];rfl
  exact ⟨v125,p116.trans (p119.trans (p122.trans (p125))),⟨⟨live,r.df,r.stack,r.owner,r.frame⟩,pc127,h.sp,h.fromAddr,h.dest,h.size⟩,rfl,rfl,rfl⟩


theorem assign96 (e : Entry base s) (r : Resident base s t) (pc : t.rip = base+96) :
    ∃ u, Path base t [⟨base+96,8,[]⟩] u ∧ Resident base s u ∧ u.rip = base+104 ∧
      u.mem = t.mem ∧ u.regs.rsp = t.regs.rsp ∧ u.regs.r13 = t.regs.r13 ∧
      u.regs.rdi = t.regs.r12+272 ∧ u.regs.rsi = t.regs.rsi ∧ u.regs.r12 = t.regs.r12 := by
  have next : t.rip+8 = base+104 := by rw [pc,BitVec.add_assoc];rfl
  exact ⟨op96 t,single96 (s:=t) (r.image e) pc r.live,⟨r.live,r.df,r.stack,r.owner,r.frame⟩,next,
    rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem assign104 (e : Entry base s) (r : Resident base s t) (pc : t.rip = base+104) :
    ∃ u, Path base t [⟨base+104,7,[]⟩] u ∧ Resident base s u ∧ u.rip = base+111 ∧
      u.mem = t.mem ∧ u.regs.rsp = t.regs.rsp ∧ u.regs.r13 = t.regs.r13 ∧
      u.regs.rsi = t.regs.rbx+1896 ∧ u.regs.rdi = t.regs.rdi ∧ u.regs.r12 = t.regs.r12 := by
  have next : t.rip+7 = base+111 := by rw [pc,BitVec.add_assoc];rfl
  exact ⟨op104 t,single104 (s:=t) (r.image e) pc r.live,⟨r.live,r.df,r.stack,r.owner,r.frame⟩,next,
    rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem assign111 (e : Entry base s) (r : Resident base s t) (pc : t.rip = base+111) :
    ∃ u, Path base t [⟨base+111,5,[]⟩] u ∧ Resident base s u ∧ u.rip = base+116 ∧
      u.mem = t.mem ∧ u.regs.rsp = t.regs.rsp ∧ u.regs.r13 = t.regs.r13 ∧
      u.regs.rdx = 48 ∧ u.regs.rdi = t.regs.rdi ∧ u.regs.rsi = t.regs.rsi ∧ u.regs.r12 = t.regs.r12 := by
  have next : t.rip+5 = base+116 := by rw [pc,BitVec.add_assoc];rfl
  exact ⟨op111 t,single111 (s:=t) (r.image e) pc r.live,⟨r.live,r.df,r.stack,r.owner,r.frame⟩,next,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem moveAlign (e : Entry base s) (r : Resident base s t) (pc : t.rip = base+96) (sp : t.regs.rsp = work s)
    (space : t.regs.r12 = s.regs.rbx+1336) :
    ∃ u, Path base t (moveAlignLog base s) u ∧ Armed base s u (s.regs.rbx+1896) 1608 48 127 ∧
      u.mem = t.mem ∧ u.regs.r12 = t.regs.r12 ∧ u.regs.r13 = t.regs.r13 := by
  obtain ⟨v96,p96,r96,pc104,m96,sp96,idx96,rdi96,rsi96,r1296⟩ := assign96 e r pc
  obtain ⟨v104,p104,r104,pc111,m104,sp104,idx104,rsi104,rdi104,r12104⟩ := assign104 e r96 pc104
  obtain ⟨v111,p111,r111,pc116,m111,sp111,idx111,rdx111,rdi111,rsi111,r12111⟩ := assign111 e r104 pc111
  have srcEq : v111.regs.rsi = s.regs.rbx+1896 := by
    rw [rsi111,rsi104,r96.owner]
  have dstEq : v111.regs.rdi = field (pointers base s) 1608 := by
    rw [rdi111,rdi104,rdi96,space,BitVec.add_assoc];rfl
  have armed : Armed base s v111 (s.regs.rbx+1896) 1608 48 116 :=
    ⟨r111,pc116,by rw [sp111,sp104,sp96,sp],srcEq,dstEq,rdx111⟩
  obtain ⟨u,path,ready,mem,spaceEq,index⟩ := moveBranch e armed (moveTransfer e)
  have first : Path base t [⟨base+96,8,[]⟩,
   ⟨base+104,7,[]⟩,
   ⟨base+111,5,[]⟩] v111 := p96.trans (p104.trans (p111))
  exact ⟨u,first.trans path,ready,by rw [mem,m111,m104,m96],by rw [spaceEq,r12111,r12104,r1296],
    index.trans (idx111.trans (idx104.trans (idx96)))⟩

def sealAlignLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+229,4,[(.read,work s,8)]⟩,
   ⟨base+233,5,[]⟩,
   ⟨base+238,5,[]⟩] ++ [⟨base+243,3,[]⟩,
   ⟨base+246,3,[]⟩,
   ⟨base+249,3,[]⟩,
   ⟨base+252,2,[]⟩]

theorem sealBranch (e : Entry base s) (h : Armed base s t src i k 243)
    (g : Transfer base s src i k) :
    ∃ u, Path base t [⟨base+243,3,[]⟩,
   ⟨base+246,3,[]⟩,
   ⟨base+249,3,[]⟩,
   ⟨base+252,2,[]⟩] u ∧ Armed base s u src i k 254 ∧
      u.mem = t.mem ∧ u.regs.r12 = t.regs.r12 ∧ u.regs.r13 = t.regs.r13 := by
  have r := h.toResident
  have code := r.image e
  have live := r.live
  have pc : t.rip = base+243 := h.pc
  have al : Quic.SendVN.alignedPair t.regs.rdi t.regs.rsi := by
    rw [h.dest,h.fromAddr]
    exact g.aligned
  have p243 := single243 (s:=t) code pc live
  let v243 := op243 t
  have pc246 : v243.rip = base+246 := by
    change t.rip+3 = _
    rw [pc,BitVec.add_assoc];rfl
  have p246 := single246 (s:=v243) code pc246 live
  let v246 := op246 v243
  have pc249 : v246.rip = base+249 := by
    change v243.rip+3 = _
    rw [pc246,BitVec.add_assoc];rfl
  have p249 := single249 (s:=v246) code pc249 live
  let v249 := op249 v246
  have pc252 : v249.rip = base+252 := by
    change v246.rip+3 = _
    rw [pc249,BitVec.add_assoc];rfl
  have p252 := single252 (s:=v249) code pc252 live
  have no252 : Cc.ne.eval v249.flags = false := by
    change Cc.ne.eval (Flags.logic .b ((t.regs.rdi ||| t.regs.rsi) &&& 7) v246.undefBit.1 v246.flags) = _
    rw [Quic.ExpandLabel.X86_64.flagEq,decide_eq_true al];rfl
  unfold op252 at p252
  rw [no252,if_neg (by decide)] at p252
  let v252 := {v249 with rip := v249.rip+2#64}
  have pc254 : v252.rip = base+254 := by
    change v249.rip+2 = _
    rw [pc252,BitVec.add_assoc];rfl
  exact ⟨v252,p243.trans (p246.trans (p249.trans (p252))),⟨⟨live,r.df,r.stack,r.owner,r.frame⟩,pc254,h.sp,h.fromAddr,h.dest,h.size⟩,rfl,rfl,rfl⟩

theorem sealAlign (e : Entry base s) (r : Resident base s t) (pc : t.rip = base+229) (sp : t.regs.rsp = work s)
    (slotEq : t.mem.readSize .q (work s) = slot (pointers base s) d) :
    ∃ u, Path base t (sealAlignLog base s) u ∧ Armed base s u (work s+32) d.slot 32 254 ∧
      u.mem = t.mem ∧ u.regs.r12 = t.regs.r12 ∧ u.regs.r13 = t.regs.r13 := by
  have code := r.image e
  have live := r.live
  have p229 := single229 (s:=t) code pc live
  have a229 : t.regs.rsp = work s := sp
  rw [a229] at p229
  let v229 := op229 t
  have pc233 : v229.rip = base+233 := by
    change t.rip+4 = _
    rw [pc,BitVec.add_assoc];rfl
  have p233 := single233 (s:=v229) code pc233 live
  let v233 := op233 v229
  have pc238 : v233.rip = base+238 := by
    change v229.rip+5 = _
    rw [pc233,BitVec.add_assoc];rfl
  have p238 := single238 (s:=v233) code pc238 live
  let v238 := op238 v233
  have pc243 : v238.rip = base+243 := by
    change v233.rip+5 = _
    rw [pc238,BitVec.add_assoc];rfl
  have srcEq : v238.regs.rsi = (work s+32) := by change t.regs.rsp+32 = _;rw [sp]
  have dstEq : v238.regs.rdi = field (pointers base s) d.slot := by change t.mem.readSize .q t.regs.rsp = _;rw [sp];exact slotEq
  have armed : Armed base s v238 (work s+32) d.slot 32 243 :=
    ⟨⟨live,r.df,r.stack,r.owner,r.frame⟩,pc243,sp,srcEq,dstEq,rfl⟩
  obtain ⟨u,path,ready,mem,spaceEq,index⟩ := sealBranch e armed (secretTransfer e d)
  have first : Path base t [⟨base+229,4,[(.read,work s,8)]⟩,
   ⟨base+233,5,[]⟩,
   ⟨base+238,5,[]⟩] v238 := p229.trans (p233.trans (p238))
  exact ⟨u,first.trans path,ready,mem,spaceEq,index⟩

end Quic.KeyUpdate.X86_64
