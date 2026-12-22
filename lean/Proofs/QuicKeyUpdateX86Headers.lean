import Proofs.QuicKeyUpdateX86Align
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

theorem nextHeader (s : Cpu) : work s+72 = spillAddress s 8 := by unfold work spillAddress;bv_omega

theorem countWord (e : Entry base s) (m : Mem) (k z w : Val) :
    (((m.writeSize .q (spillAddress s 9) k).writeSize .q (spillAddress s 8) z).writeSize .q
      (inner s) w).readSize .q (work s+64) = k := by
  rw [header,show inner s = spillAddress s 18 by rfl,
    read_other_word e _ _ (by decide) (by decide) (by decide),
    read_other_word e _ _ (by decide) (by decide) (by decide),read_write_word]

theorem tempKept (e : Entry base s) (m : Mem) (k z w : Val) :
    collect (((m.writeSize .q (spillAddress s 9) k).writeSize .q (spillAddress s 8) z).writeSize .q
      (inner s) w).read (work s+32) 32 = collect m.read (work s+32) 32 := by
  rw [show inner s = spillAddress s 18 by rfl,stableTemp e (by decide),stableTemp e (by decide),
    stableTemp e (by decide)]

def saveHeaderLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+52,5,[(.write,work s+64,8)]⟩,
   ⟨base+57,4,[]⟩,
   ⟨base+61,5,[(.write,work s+72,8)]⟩,
   ⟨base+66,5,[]⟩] ++ [⟨base+71,5,[(.write,work s-8,8)]⟩]

theorem saveHeader (e : Entry base s) (h : Armed base s t src i k 52) :
    ∃ u, Path base t (saveHeaderLog base s) u ∧ CopyArgs base s u src i k 76 ∧
      Outside (bottom s) 1856 t.mem.read u.mem.read ∧
      collect u.mem.read (work s+32) 32 = collect t.mem.read (work s+32) 32 ∧
      u.regs.r12 = t.regs.r12 ∧ u.regs.r13 = t.regs.r13 := by
  have r := h.toResident
  have sp := h.sp
  have pc : t.rip = base+52 := h.pc
  have p52 := single52 (s:=t) (r.image e) pc r.live
  have a52 : t.regs.rsp = work s := sp
  rw [a52] at p52
  let v52 := op52 t
  have pc57 : v52.rip = base+57 := by
    change t.rip+5 = _
    rw [pc,BitVec.add_assoc];rfl
  have m1 : v52.mem = t.mem.writeSize .q (spillAddress s 9) t.regs.rdx := by
    change t.mem.writeSize .q (t.regs.rsp+64) t.regs.rdx = _
    rw [sp,header]
  have first := r.store e (n:=9) (by decide) (by decide) _ m1 r.live r.df r.owner
  have p57 := single57 (s:=v52) (first.image e) pc57 first.live
  let v57 := op57 v52
  have pc61 : v57.rip = base+61 := by
    change v52.rip+4 = _
    rw [pc57,BitVec.add_assoc];rfl
  have p61 := single61 (s:=v57) (first.image e) pc61 first.live
  have a61 : v57.regs.rsp = work s := sp
  rw [a61] at p61
  let v61 := op61 v57
  have pc66 : v61.rip = base+66 := by
    change v57.rip+5 = _
    rw [pc61,BitVec.add_assoc];rfl
  have m2 : v61.mem = v52.mem.writeSize .q (spillAddress s 8) v57.regs.rcx := by
    change v52.mem.writeSize .q (v57.regs.rsp+72) v57.regs.rcx = _
    rw [a61,nextHeader]
  have second := first.store e (n:=8) (by decide) (by decide) _ m2 first.live first.df first.owner
  have p66 := single66 (s:=v61) (second.image e) pc66 second.live
  let v66 := op66 v61
  have pc71 : v66.rip = base+71 := by
    change v61.rip+5 = _
    rw [pc66,BitVec.add_assoc];rfl
  have q : Resident base s v66 := ⟨second.live,second.df,second.stack,second.owner,second.frame⟩
  have edge := call71 e q pc71 sp
  have link := pushed q e (copyPC base) 76 (by decide)
  let u := pushReturn base s v66 (copyPC base) 76
  have mem : u.mem = ((t.mem.writeSize .q (spillAddress s 9) t.regs.rdx).writeSize .q
      (spillAddress s 8) v57.regs.rcx).writeSize .q (inner s) (offset base 76) := by
    change v61.mem.writeSize .q (inner s) (offset base 76) = _
    rw [m2,m1]
  refine ⟨u,(p52.trans (p57.trans (p61.trans (p66)))).trans edge,
    ⟨link,rfl,h.fromAddr,h.dest,?_,?_⟩,?_,?_,rfl,rfl⟩
  · change v61.regs.rsp+64 = _
    rw [show v61.regs.rsp = work s from sp]
  · rw [mem,countWord e];exact h.size
  · have a := storeOutside e (n:=9) (by decide) (by decide) m1
    have b := storeOutside e (n:=8) (by decide) (by decide) m2
    exact (a.trans b).trans (pushedOutside e v66 (copyPC base) 76)
  · rw [mem,tempKept e]

def moveHeaderLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+127,5,[(.write,work s+64,8)]⟩,
   ⟨base+132,4,[]⟩,
   ⟨base+136,5,[(.write,work s+72,8)]⟩,
   ⟨base+141,5,[]⟩] ++ [⟨base+146,5,[(.write,work s-8,8)]⟩]

theorem moveHeader (e : Entry base s) (h : Armed base s t src i k 127) :
    ∃ u, Path base t (moveHeaderLog base s) u ∧ CopyArgs base s u src i k 151 ∧
      Outside (bottom s) 1856 t.mem.read u.mem.read ∧
      collect u.mem.read (work s+32) 32 = collect t.mem.read (work s+32) 32 ∧
      u.regs.r12 = t.regs.r12 ∧ u.regs.r13 = t.regs.r13 := by
  have r := h.toResident
  have sp := h.sp
  have pc : t.rip = base+127 := h.pc
  have p127 := single127 (s:=t) (r.image e) pc r.live
  have a127 : t.regs.rsp = work s := sp
  rw [a127] at p127
  let v127 := op127 t
  have pc132 : v127.rip = base+132 := by
    change t.rip+5 = _
    rw [pc,BitVec.add_assoc];rfl
  have m1 : v127.mem = t.mem.writeSize .q (spillAddress s 9) t.regs.rdx := by
    change t.mem.writeSize .q (t.regs.rsp+64) t.regs.rdx = _
    rw [sp,header]
  have first := r.store e (n:=9) (by decide) (by decide) _ m1 r.live r.df r.owner
  have p132 := single132 (s:=v127) (first.image e) pc132 first.live
  let v132 := op132 v127
  have pc136 : v132.rip = base+136 := by
    change v127.rip+4 = _
    rw [pc132,BitVec.add_assoc];rfl
  have p136 := single136 (s:=v132) (first.image e) pc136 first.live
  have a136 : v132.regs.rsp = work s := sp
  rw [a136] at p136
  let v136 := op136 v132
  have pc141 : v136.rip = base+141 := by
    change v132.rip+5 = _
    rw [pc136,BitVec.add_assoc];rfl
  have m2 : v136.mem = v127.mem.writeSize .q (spillAddress s 8) v132.regs.rcx := by
    change v127.mem.writeSize .q (v132.regs.rsp+72) v132.regs.rcx = _
    rw [a136,nextHeader]
  have second := first.store e (n:=8) (by decide) (by decide) _ m2 first.live first.df first.owner
  have p141 := single141 (s:=v136) (second.image e) pc141 second.live
  let v141 := op141 v136
  have pc146 : v141.rip = base+146 := by
    change v136.rip+5 = _
    rw [pc141,BitVec.add_assoc];rfl
  have q : Resident base s v141 := ⟨second.live,second.df,second.stack,second.owner,second.frame⟩
  have edge := call146 e q pc146 sp
  have link := pushed q e (copyPC base) 151 (by decide)
  let u := pushReturn base s v141 (copyPC base) 151
  have mem : u.mem = ((t.mem.writeSize .q (spillAddress s 9) t.regs.rdx).writeSize .q
      (spillAddress s 8) v132.regs.rcx).writeSize .q (inner s) (offset base 151) := by
    change v136.mem.writeSize .q (inner s) (offset base 151) = _
    rw [m2,m1]
  refine ⟨u,(p127.trans (p132.trans (p136.trans (p141)))).trans edge,
    ⟨link,rfl,h.fromAddr,h.dest,?_,?_⟩,?_,?_,rfl,rfl⟩
  · change v136.regs.rsp+64 = _
    rw [show v136.regs.rsp = work s from sp]
  · rw [mem,countWord e];exact h.size
  · have a := storeOutside e (n:=9) (by decide) (by decide) m1
    have b := storeOutside e (n:=8) (by decide) (by decide) m2
    exact (a.trans b).trans (pushedOutside e v141 (copyPC base) 151)
  · rw [mem,tempKept e]

def sealHeaderLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+254,5,[(.write,work s+64,8)]⟩,
   ⟨base+259,4,[]⟩,
   ⟨base+263,5,[(.write,work s+72,8)]⟩,
   ⟨base+268,5,[]⟩] ++ [⟨base+273,5,[(.write,work s-8,8)]⟩]

theorem sealHeader (e : Entry base s) (h : Armed base s t src i k 254) :
    ∃ u, Path base t (sealHeaderLog base s) u ∧ CopyArgs base s u src i k 278 ∧
      Outside (bottom s) 1856 t.mem.read u.mem.read ∧
      collect u.mem.read (work s+32) 32 = collect t.mem.read (work s+32) 32 ∧
      u.regs.r12 = t.regs.r12 ∧ u.regs.r13 = t.regs.r13 := by
  have r := h.toResident
  have sp := h.sp
  have pc : t.rip = base+254 := h.pc
  have p254 := single254 (s:=t) (r.image e) pc r.live
  have a254 : t.regs.rsp = work s := sp
  rw [a254] at p254
  let v254 := op254 t
  have pc259 : v254.rip = base+259 := by
    change t.rip+5 = _
    rw [pc,BitVec.add_assoc];rfl
  have m1 : v254.mem = t.mem.writeSize .q (spillAddress s 9) t.regs.rdx := by
    change t.mem.writeSize .q (t.regs.rsp+64) t.regs.rdx = _
    rw [sp,header]
  have first := r.store e (n:=9) (by decide) (by decide) _ m1 r.live r.df r.owner
  have p259 := single259 (s:=v254) (first.image e) pc259 first.live
  let v259 := op259 v254
  have pc263 : v259.rip = base+263 := by
    change v254.rip+4 = _
    rw [pc259,BitVec.add_assoc];rfl
  have p263 := single263 (s:=v259) (first.image e) pc263 first.live
  have a263 : v259.regs.rsp = work s := sp
  rw [a263] at p263
  let v263 := op263 v259
  have pc268 : v263.rip = base+268 := by
    change v259.rip+5 = _
    rw [pc263,BitVec.add_assoc];rfl
  have m2 : v263.mem = v254.mem.writeSize .q (spillAddress s 8) v259.regs.rcx := by
    change v254.mem.writeSize .q (v259.regs.rsp+72) v259.regs.rcx = _
    rw [a263,nextHeader]
  have second := first.store e (n:=8) (by decide) (by decide) _ m2 first.live first.df first.owner
  have p268 := single268 (s:=v263) (second.image e) pc268 second.live
  let v268 := op268 v263
  have pc273 : v268.rip = base+273 := by
    change v263.rip+5 = _
    rw [pc268,BitVec.add_assoc];rfl
  have q : Resident base s v268 := ⟨second.live,second.df,second.stack,second.owner,second.frame⟩
  have edge := call273 e q pc273 sp
  have link := pushed q e (copyPC base) 278 (by decide)
  let u := pushReturn base s v268 (copyPC base) 278
  have mem : u.mem = ((t.mem.writeSize .q (spillAddress s 9) t.regs.rdx).writeSize .q
      (spillAddress s 8) v259.regs.rcx).writeSize .q (inner s) (offset base 278) := by
    change v263.mem.writeSize .q (inner s) (offset base 278) = _
    rw [m2,m1]
  refine ⟨u,(p254.trans (p259.trans (p263.trans (p268)))).trans edge,
    ⟨link,rfl,h.fromAddr,h.dest,?_,?_⟩,?_,?_,rfl,rfl⟩
  · change v263.regs.rsp+64 = _
    rw [show v263.regs.rsp = work s from sp]
  · rw [mem,countWord e];exact h.size
  · have a := storeOutside e (n:=9) (by decide) (by decide) m1
    have b := storeOutside e (n:=8) (by decide) (by decide) m2
    exact (a.trans b).trans (pushedOutside e v268 (copyPC base) 278)
  · rw [mem,tempKept e]

end Quic.KeyUpdate.X86_64
