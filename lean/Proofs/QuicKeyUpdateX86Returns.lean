import Proofs.QuicKeyUpdateX86Headers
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

def saveReturnLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+76,5,[(.read,work s+64,8)]⟩,
   ⟨base+81,5,[(.read,work s+72,8)]⟩,
   ⟨base+86,2,[]⟩]

theorem saveReturn (e : Entry base s) (r : Resident base s t)
    (pc : t.rip = base+76) (sp : t.regs.rsp = work s) :
    ∃ u, Path base t (saveReturnLog base s) u ∧ Resident base s u ∧ u.rip = base+96 ∧
      u.regs.rsp = work s ∧ u.mem = t.mem ∧ u.regs.r12 = t.regs.r12 ∧ u.regs.r13 = t.regs.r13 := by
  have p76 := single76 (s:=t) (r.image e) pc r.live
  have a76 : t.regs.rsp = work s := sp
  rw [a76] at p76
  let v76 := op76 t
  have pc81 : v76.rip = base+81 := by
    change t.rip+5 = _
    rw [pc,BitVec.add_assoc];rfl
  have p81 := single81 (s:=v76) (r.image e) pc81 r.live
  have a81 : v76.regs.rsp = work s := sp
  rw [a81] at p81
  let v81 := op81 v76
  have pc86 : v81.rip = base+86 := by
    change v76.rip+5 = _
    rw [pc81,BitVec.add_assoc];rfl
  have target86 : v81.rip+2#64+8#64 = base+96 := by rw [pc86,BitVec.add_assoc,BitVec.add_assoc];rfl
  have p86 := single86 (s:=v81) (r.image e) pc86 r.live (by rw [target86];exact e.codeValid 96 (by decide))
  let v86 := op86 v81
  have pc96 : v86.rip = base+96 := target86
  exact ⟨v86,p76.trans (p81.trans (p86)),⟨r.live,r.df,r.stack,r.owner,r.frame⟩,pc96,sp,rfl,rfl,rfl⟩

def moveReturnLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+151,5,[(.read,work s+64,8)]⟩,
   ⟨base+156,5,[(.read,work s+72,8)]⟩,
   ⟨base+161,2,[]⟩]

theorem moveReturn (e : Entry base s) (r : Resident base s t)
    (pc : t.rip = base+151) (sp : t.regs.rsp = work s) :
    ∃ u, Path base t (moveReturnLog base s) u ∧ Resident base s u ∧ u.rip = base+171 ∧
      u.regs.rsp = work s ∧ u.mem = t.mem ∧ u.regs.r12 = t.regs.r12 ∧ u.regs.r13 = t.regs.r13 := by
  have p151 := single151 (s:=t) (r.image e) pc r.live
  have a151 : t.regs.rsp = work s := sp
  rw [a151] at p151
  let v151 := op151 t
  have pc156 : v151.rip = base+156 := by
    change t.rip+5 = _
    rw [pc,BitVec.add_assoc];rfl
  have p156 := single156 (s:=v151) (r.image e) pc156 r.live
  have a156 : v151.regs.rsp = work s := sp
  rw [a156] at p156
  let v156 := op156 v151
  have pc161 : v156.rip = base+161 := by
    change v151.rip+5 = _
    rw [pc156,BitVec.add_assoc];rfl
  have target161 : v156.rip+2#64+8#64 = base+171 := by rw [pc161,BitVec.add_assoc,BitVec.add_assoc];rfl
  have p161 := single161 (s:=v156) (r.image e) pc161 r.live (by rw [target161];exact e.codeValid 171 (by decide))
  let v161 := op161 v156
  have pc171 : v161.rip = base+171 := target161
  exact ⟨v161,p151.trans (p156.trans (p161)),⟨r.live,r.df,r.stack,r.owner,r.frame⟩,pc171,sp,rfl,rfl,rfl⟩

def sealReturnLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+278,5,[(.read,work s+64,8)]⟩,
   ⟨base+283,5,[(.read,work s+72,8)]⟩,
   ⟨base+288,2,[]⟩]

theorem sealReturn (e : Entry base s) (r : Resident base s t)
    (pc : t.rip = base+278) (sp : t.regs.rsp = work s) :
    ∃ u, Path base t (sealReturnLog base s) u ∧ Resident base s u ∧ u.rip = base+298 ∧
      u.regs.rsp = work s ∧ u.mem = t.mem ∧ u.regs.r12 = t.regs.r12 ∧ u.regs.r13 = t.regs.r13 := by
  have p278 := single278 (s:=t) (r.image e) pc r.live
  have a278 : t.regs.rsp = work s := sp
  rw [a278] at p278
  let v278 := op278 t
  have pc283 : v278.rip = base+283 := by
    change t.rip+5 = _
    rw [pc,BitVec.add_assoc];rfl
  have p283 := single283 (s:=v278) (r.image e) pc283 r.live
  have a283 : v278.regs.rsp = work s := sp
  rw [a283] at p283
  let v283 := op283 v278
  have pc288 : v283.rip = base+288 := by
    change v278.rip+5 = _
    rw [pc283,BitVec.add_assoc];rfl
  have target288 : v283.rip+2#64+8#64 = base+298 := by rw [pc288,BitVec.add_assoc,BitVec.add_assoc];rfl
  have p288 := single288 (s:=v283) (r.image e) pc288 r.live (by rw [target288];exact e.codeValid 298 (by decide))
  let v288 := op288 v283
  have pc298 : v288.rip = base+298 := target288
  exact ⟨v288,p278.trans (p283.trans (p288)),⟨r.live,r.df,r.stack,r.owner,r.frame⟩,pc298,sp,rfl,rfl,rfl⟩

end Quic.KeyUpdate.X86_64
