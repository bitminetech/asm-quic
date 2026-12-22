import Proofs.QuicExpandLabelX86Link
import Proofs.QuicExpandLabelX86Pack

namespace Quic.ExpandLabel.X86_64
open Quic.HkdfExtract
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.ExpandLabel.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

variable {dst : Val} {pc : Nat}

structure Called (os : OS) (base : Val) (s t : Cpu) : Prop where
  prepared : Prepared (hmacPC (win os) base) (bottom s) t (parameters s)
  fields : Meta s t.mem
  fixed : Fixed s t.mem
  ret : t.mem.readSize .q (t.regs.get .rsp) = base+424

def prepareLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+320,5,[(.read,spot s 864+24,8)]⟩,
   ⟨base+325,5,[(.write,spot s 864+104,8)]⟩,
   ⟨base+330,9,[(.write,spot s 864+88,8)]⟩,
   ⟨base+339,9,[(.write,spot s 864+96,8)]⟩,
   ⟨base+348,5,[(.read,spot s 864+8,8)]⟩,
   ⟨base+353,8,[(.write,spot s 864+192,8)]⟩,
   ⟨base+361,12,[(.write,spot s 864+200,8)]⟩,
   ⟨base+373,12,[(.write,spot s 864+408,8)]⟩,
   ⟨base+385,5,[]⟩,
   ⟨base+390,5,[]⟩,
   ⟨base+395,8,[]⟩,
   ⟨base+403,8,[]⟩,
   ⟨base+411,8,[]⟩,⟨base+419,5,[(.write,spot s 864-8,8)]⟩]

theorem preparePath (e : Entry os base s) (h : At base s t 320)
    (payload : Payload s t.mem) (last : t.regs.rax = atByte (spot s 976) (total s)) :
    ∃ u, Path base t (prepareLog base s) u ∧ Called os base s u := by
  let z320 := t
  have sp := h.sp
  have pc320 : z320.rip = base+320 := h.pc
  have f320 := h.fixed
  have p320 := single320 (s:=z320) (f320.code e) pc320 h.live
  have sp320 : z320.regs.rsp = spot s 864 := sp
  rw [sp320] at p320
  let z325 := op320 z320
  have pc325 : z325.rip = base+325 := by
    change z320.rip+5 = _
    rw [pc320,BitVec.add_assoc];rfl
  have p325 := single325 (s:=z325) (f320.code e) pc325 h.live
  have sp325 : z325.regs.rsp = spot s 864 := sp
  rw [sp325] at p325
  let z330 := op325 z325
  have pc330 : z330.rip = base+330 := by
    change z325.rip+5 = _
    rw [pc325,BitVec.add_assoc];rfl
  have a325 : z325.regs.rsp+104 = spot s 968 := by
    rw [sp325];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have mem330 : z330.mem = z320.mem.writeSize .q (spot s 968) (z325.regs.rax) := by
    rw [← a325];rfl
  have d330 : Delta (bottom s) 968 8 z320.mem.read z330.mem.read := by
    rw [mem330];exact stored _ _ e _ (by decide)
  have f330 : Fixed s z330.mem := f320.next e d330 (by decide)
  have p330 := single330 (s:=z330) (f330.code e) pc330 h.live
  have sp330 : z330.regs.rsp = spot s 864 := sp
  rw [sp330] at p330
  let z339 := op330 z330
  have pc339 : z339.rip = base+339 := by
    change z330.rip+9 = _
    rw [pc330,BitVec.add_assoc];rfl
  have a330 : z330.regs.rsp+88 = spot s 952 := by
    rw [sp330];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have mem339 : z339.mem = z330.mem.writeSize .q (spot s 952) (104) := by
    rw [← a330];rfl
  have d339 : Delta (bottom s) 952 8 z330.mem.read z339.mem.read := by
    rw [mem339];exact stored _ _ e _ (by decide)
  have f339 : Fixed s z339.mem := f330.next e d339 (by decide)
  have p339 := single339 (s:=z339) (f339.code e) pc339 h.live
  have sp339 : z339.regs.rsp = spot s 864 := sp
  rw [sp339] at p339
  let z348 := op339 z339
  have pc348 : z348.rip = base+348 := by
    change z339.rip+9 = _
    rw [pc339,BitVec.add_assoc];rfl
  have a339 : z339.regs.rsp+96 = spot s 960 := by
    rw [sp339];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have mem348 : z348.mem = z339.mem.writeSize .q (spot s 960) (24) := by
    rw [← a339];rfl
  have d348 : Delta (bottom s) 960 8 z339.mem.read z348.mem.read := by
    rw [mem348];exact stored _ _ e _ (by decide)
  have f348 : Fixed s z348.mem := f339.next e d348 (by decide)
  have p348 := single348 (s:=z348) (f348.code e) pc348 h.live
  have sp348 : z348.regs.rsp = spot s 864 := sp
  rw [sp348] at p348
  let z353 := op348 z348
  have pc353 : z353.rip = base+353 := by
    change z348.rip+5 = _
    rw [pc348,BitVec.add_assoc];rfl
  have p353 := single353 (s:=z353) (f348.code e) pc353 h.live
  have sp353 : z353.regs.rsp = spot s 864 := sp
  rw [sp353] at p353
  let z361 := op353 z353
  have pc361 : z361.rip = base+361 := by
    change z353.rip+8 = _
    rw [pc353,BitVec.add_assoc];rfl
  have a353 : z353.regs.rsp+192 = spot s 1056 := by
    rw [sp353];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have mem361 : z361.mem = z348.mem.writeSize .q (spot s 1056) (z353.regs.rax) := by
    rw [← a353];rfl
  have d361 : Delta (bottom s) 1056 8 z348.mem.read z361.mem.read := by
    rw [mem361];exact stored _ _ e _ (by decide)
  have f361 : Fixed s z361.mem := f348.next e d361 (by decide)
  have p361 := single361 (s:=z361) (f361.code e) pc361 h.live
  have sp361 : z361.regs.rsp = spot s 864 := sp
  rw [sp361] at p361
  let z373 := op361 z361
  have pc373 : z373.rip = base+373 := by
    change z361.rip+12 = _
    rw [pc361,BitVec.add_assoc];rfl
  have a361 : z361.regs.rsp+200 = spot s 1064 := by
    rw [sp361];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have mem373 : z373.mem = z361.mem.writeSize .q (spot s 1064) (208) := by
    rw [← a361];rfl
  have d373 : Delta (bottom s) 1064 8 z361.mem.read z373.mem.read := by
    rw [mem373];exact stored _ _ e _ (by decide)
  have f373 : Fixed s z373.mem := f361.next e d373 (by decide)
  have p373 := single373 (s:=z373) (f373.code e) pc373 h.live
  have sp373 : z373.regs.rsp = spot s 864 := sp
  rw [sp373] at p373
  let z385 := op373 z373
  have pc385 : z385.rip = base+385 := by
    change z373.rip+12 = _
    rw [pc373,BitVec.add_assoc];rfl
  have a373 : z373.regs.rsp+408 = spot s 1272 := by
    rw [sp373];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have mem385 : z385.mem = z373.mem.writeSize .q (spot s 1272) (88) := by
    rw [← a373];rfl
  have d385 : Delta (bottom s) 1272 8 z373.mem.read z385.mem.read := by
    rw [mem385];exact stored _ _ e _ (by decide)
  have f385 : Fixed s z385.mem := f373.next e d385 (by decide)
  have p385 := single385 (s:=z385) (f385.code e) pc385 h.live
  let z390 := op385 z385
  have pc390 : z390.rip = base+390 := by
    change z385.rip+5 = _
    rw [pc385,BitVec.add_assoc];rfl
  have p390 := single390 (s:=z390) (f385.code e) pc390 h.live
  let z395 := op390 z390
  have pc395 : z395.rip = base+395 := by
    change z390.rip+5 = _
    rw [pc390,BitVec.add_assoc];rfl
  have p395 := single395 (s:=z395) (f385.code e) pc395 h.live
  let z403 := op395 z395
  have pc403 : z403.rip = base+403 := by
    change z395.rip+8 = _
    rw [pc395,BitVec.add_assoc];rfl
  have p403 := single403 (s:=z403) (f385.code e) pc403 h.live
  let z411 := op403 z403
  have pc411 : z411.rip = base+411 := by
    change z403.rip+8 = _
    rw [pc403,BitVec.add_assoc];rfl
  have p411 := single411 (s:=z411) (f385.code e) pc411 h.live
  let z419 := op411 z411
  have pc419 : z419.rip = base+419 := by
    change z411.rip+8 = _
    rw [pc411,BitVec.add_assoc];rfl
  have count : z325.regs.rax = BitVec.ofNat 64 (total s) := by
    change t.regs.rax - t.mem.readSize .q (t.regs.rsp+24) = _
    rw [sp,show spot s 864+24 = spot s 888 from plus (bottom s) 864 24,payload.contents.ptr,last]
    unfold atByte
    bv_omega
  have c330 := payload.keep e d330 (by decide) (by decide) (by decide)
  have c339 := c330.keep e d339 (by decide) (by decide) (by decide)
  have c348 := c339.keep e d348 (by decide) (by decide) (by decide)
  have c361 := c348.keep e d361 (by decide) (by decide) (by decide)
  have c373 := c361.keep e d373 (by decide) (by decide) (by decide)
  have c385 := c373.keep e d385 (by decide) (by decide) (by decide)
  have len : z353.regs.rax = s.regs.r9 := by
    change z348.mem.readSize .q (t.regs.rsp+8) = _
    rw [sp,show spot s 864+8 = spot s 872 from plus (bottom s) 864 8,c348.contents.fields.len]
  let v := invoke s z419 (callee os base) (base+424)
  have jump := call419 (t:=z419) e f385 pc419 h.live sp
  have slot : v.mem = z385.mem.writeSize .q (spot s 856) (base+424) := rfl
  have ds : Delta (bottom s) 856 8 z385.mem.read v.mem.read := by
    rw [slot];exact stored _ _ e _ (by decide)
  have c := c385.keep e ds (by decide) (by decide) (by decide)
  have fixed := f385.next e ds (by decide)
  have ret : v.mem.readSize .q (v.regs.get .rsp) = base+424 := read_write_word _ _ _
  have staged : Staged (bottom s) 896 (Crypto.X86_64.byteView v.mem) (parameters s) := by
    apply c.staged e
    · rw [wordKept e ds (by decide) (by decide) (by decide),
        wordKept e d385 (by decide) (by decide) (by decide),
        wordKept e d373 (by decide) (by decide) (by decide),
        wordKept e d361 (by decide) (by decide) (by decide),
        wordKept e d348 (by decide) (by decide) (by decide),
        mem339,
        read_write_word]
    · rw [wordKept e ds (by decide) (by decide) (by decide),
        wordKept e d385 (by decide) (by decide) (by decide),
        wordKept e d373 (by decide) (by decide) (by decide),
        wordKept e d361 (by decide) (by decide) (by decide),
        mem348,
        read_write_word]
    · rw [wordKept e ds (by decide) (by decide) (by decide),
        wordKept e d385 (by decide) (by decide) (by decide),
        wordKept e d373 (by decide) (by decide) (by decide),
        wordKept e d361 (by decide) (by decide) (by decide),
        wordKept e d348 (by decide) (by decide) (by decide),
        wordKept e d339 (by decide) (by decide) (by decide),
        mem330,
        read_write_word,count]
    · rw [wordKept e ds (by decide) (by decide) (by decide),
        wordKept e d385 (by decide) (by decide) (by decide),
        wordKept e d373 (by decide) (by decide) (by decide),
        mem361,
        read_write_word,len]
    · rw [wordKept e ds (by decide) (by decide) (by decide),
        wordKept e d385 (by decide) (by decide) (by decide),
        mem373,
        read_write_word]
    · rw [wordKept e ds (by decide) (by decide) (by decide),
        mem385,
        read_write_word]
  refine ⟨v,(p320.trans (p325.trans (p330.trans (p339.trans (p348.trans (p353.trans (p361.trans (p373.trans (p385.trans (p390.trans (p395.trans (p403.trans (p411))))))))))))).trans jump,⟨e.area,staged,rfl,?_,?_,?_,?_,?_,rfl,h.live,h.df,?_,
    fixed.crypto e⟩,c.contents.fields,fixed,ret⟩
  · change t.regs.rsp+32 = _
    rw [sp];exact plus _ _ 32
  · change t.regs.rsp+88 = _
    rw [sp];exact plus _ _ 88
  · change t.regs.rsp+192 = _
    rw [sp];exact plus _ _ 192
  · change t.regs.rsp+200 = _
    rw [sp];exact plus _ _ 200
  · change t.regs.rsp+408 = _
    rw [sp];exact plus _ _ 408
  · rw [ret];exact e.codeValid 424 (by decide)

def startLog (base : Val) (s : Cpu) := contextLog base s ++ [.body (prepareLog base s)]

theorem startPath (e : Entry os base s) :
    ∃ t, Outer base s (startLog base s) t ∧ Called os base s t := by
  obtain ⟨v,p,h,data,last⟩ := contextPath e
  obtain ⟨t,q,c⟩ := preparePath e h data last
  exact ⟨t,p.trans (.cons (.body q) (.done _)),c⟩

#print axioms startPath
end Quic.ExpandLabel.X86_64
