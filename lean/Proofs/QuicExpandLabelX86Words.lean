import Proofs.QuicExpandLabelX86Leaf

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

open Quic.SendVN (alignedPair)

theorem Changed.savedEnd (d : Changed m l src dst n) (e : Entry os base s)
    (g : Route s src dst n) : l.readSize .q (spot s 1368) = m.readSize .q (spot s 1368) := by
  apply read_word_unchanged
  intro j hj
  apply d.frame
  intro hit
  apply (g.dstFree _ hit).2
  change within (spot s 1360) 16 (atByte (atByte (bottom s) 1368) j)
  rw [plus,within,e.area.stack.index (by decide),e.area.stack.index (by omega)]
  omega

def wordsLog174 (base : Val) (s : Cpu) (src dst : Val) (n : Nat) : List Segment :=
  [.body [⟨base+174,8,[(.write,spot s 864+496,8)]⟩,
   ⟨base+182,4,[]⟩,
   ⟨base+186,8,[(.write,spot s 864+504,8)]⟩,
   ⟨base+194,8,[]⟩,⟨base+202,5,[(.write,spot s 864-8,8)]⟩],
   .copy (copyLog base s src dst n),
   .body [⟨base+207,8,[(.read,spot s 864+496,8)]⟩,
   ⟨base+215,8,[(.read,spot s 864+504,8)]⟩,⟨base+223,2,[]⟩]]

theorem words174 (e : Entry os base s) (arm : Armed base s t src dst n 174)
    (g : Route s src dst n) (al : alignedPair dst src) :
    ∃ u, Outer base t (wordsLog174 base s src dst n) u ∧ Moved base s t u src dst n 233 := by
  have h := arm.atSite
  let z174 := t
  have pc174 : z174.rip = base+174 := h.pc
  have sp := h.sp
  have f174 := h.fixed
  have p174 := single174 (s:=z174) (f174.code e) pc174 h.live
  have sp174 : z174.regs.rsp = spot s 864 := sp
  rw [sp174] at p174
  let z182 := op174 z174
  have pc182 : z182.rip = base+182 := by
    change z174.rip+8 = _
    rw [pc174,BitVec.add_assoc];rfl
  have a174 : z174.regs.rsp+496 = spot s 1360 := by
    rw [sp174];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have mem182 : z182.mem = z174.mem.writeSize .q (spot s 1360) (t.regs.rdx) := by
    rw [← a174];rfl
  have d182 : Delta (bottom s) 1360 8 z174.mem.read z182.mem.read := by
    rw [mem182];exact stored _ _ e _ (by decide)
  have f182 : Fixed s z182.mem := f174.next e d182 (by decide)
  have p182 := single182 (s:=z182) (f182.code e) pc182 h.live
  let z186 := op182 z182
  have pc186 : z186.rip = base+186 := by
    change z182.rip+4 = _
    rw [pc182,BitVec.add_assoc];rfl
  have p186 := single186 (s:=z186) (f182.code e) pc186 h.live
  have sp186 : z186.regs.rsp = spot s 864 := sp
  rw [sp186] at p186
  let z194 := op186 z186
  have pc194 : z194.rip = base+194 := by
    change z186.rip+8 = _
    rw [pc186,BitVec.add_assoc];rfl
  have a186 : z186.regs.rsp+504 = spot s 1368 := by
    rw [sp186];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have mem194 : z194.mem = z182.mem.writeSize .q (spot s 1368) (t.regs.rdi+t.regs.rdx) := by
    rw [← a186];rfl
  have d194 : Delta (bottom s) 1368 8 z182.mem.read z194.mem.read := by
    rw [mem194];exact stored _ _ e _ (by decide)
  have f194 : Fixed s z194.mem := f182.next e d194 (by decide)
  have p194 := single194 (s:=z194) (f194.code e) pc194 h.live
  let z202 := op194 z194
  have pc202 : z202.rip = base+202 := by
    change z194.rip+8 = _
    rw [pc194,BitVec.add_assoc];rfl
  let v := invoke s z202 (copyPC base) (base+207)
  have jump := call202 (t:=z202) e f194 pc202 h.live h.sp
  have slot : v.mem = z194.mem.writeSize .q (spot s 856) (base+207) := rfl
  have ds : Delta (bottom s) 856 8 z194.mem.read v.mem.read := by
    rw [slot];exact stored _ _ e _ (by decide)
  have leaf : Leaf base s v src dst n 207 := by
    refine ⟨h.live,h.df,rfl,f194.next e ds (by decide),arm.dest,arm.source,?_,
      read_write_word _ _ _,by decide,rfl,?_⟩
    · rw [wordKept e ds (by decide) (by decide) (by decide),
        wordKept e d194 (by decide) (by decide) (by decide),mem182,read_write_word]
      exact arm.amount
    · change t.regs.rsp+496 = _
      rw [sp];unfold spot atByte;rw [BitVec.add_assoc];rfl
  obtain ⟨mid,run,a,delta⟩ := copyLeaf e leaf g al
  have pair : Delta (bottom s) 1360 16 t.mem.read z194.mem.read :=
    (d182.widen e.area.stack (k:=1360) (l:=16) (by decide) (by decide) (by decide)).trans
      (d194.widen e.area.stack (by decide) (by decide) (by decide))
  have keep : ∀ p, untouched s p → v.mem.read p = t.mem.read p :=
    fun p hp => (ds p hp.1).trans (pair p hp.2)
  let z207 := mid
  have pc207 : z207.rip = base+207 := a.pcEq
  have f207 := a.stable
  have sp := a.sp
  have h := a
  have p207 := single207 (s:=z207) (f207.code e) pc207 h.live
  have sp207 : z207.regs.rsp = spot s 864 := sp
  rw [sp207] at p207
  let z215 := op207 z207
  have pc215 : z215.rip = base+215 := by
    change z207.rip+8 = _
    rw [pc207,BitVec.add_assoc];rfl
  have p215 := single215 (s:=z215) (f207.code e) pc215 h.live
  have sp215 : z215.regs.rsp = spot s 864 := sp
  rw [sp215] at p215
  let z223 := op215 z215
  have pc223 : z223.rip = base+223 := by
    change z215.rip+8 = _
    rw [pc215,BitVec.add_assoc];rfl
  have target : z223.rip+2#64+8#64 = base+233 := by rw [pc223,BitVec.add_assoc,BitVec.add_assoc];rfl
  have skip := single223 (s:=z223) (a.stable.code e) pc223 a.live
    (by rw [target];exact e.codeValid 233 (by decide))
  refine ⟨_,.cons (.body ((p174.trans (p182.trans (p186.trans (p194)))).trans jump))
    (.cons (.copy run) (.cons (.body ((p207.trans (p215)).trans skip)) (.done _))),
    ⟨target,a.live,a.df,a.sp,a.context,a.stable⟩,?_,
    fun p hp off => (delta.frame p off).trans (keep p hp),
    fun i hi => (delta.data i hi).trans (keep _ (g.srcFree _ (inside g.source hi)))⟩
  change mid.mem.readSize .q (mid.regs.rsp+504) = _
  have ptr : mid.regs.rsp+504 = spot s 1368 := by
    rw [sp];unfold spot atByte;rw [BitVec.add_assoc];rfl
  rw [ptr,delta.savedEnd e g,wordKept e ds (by decide) (by decide) (by decide),
    mem194,read_write_word,arm.dest,arm.amount]
  rfl

def wordsLog261 (base : Val) (s : Cpu) (src dst : Val) (n : Nat) : List Segment :=
  [.body [⟨base+261,8,[(.write,spot s 864+496,8)]⟩,
   ⟨base+269,4,[]⟩,
   ⟨base+273,8,[(.write,spot s 864+504,8)]⟩,
   ⟨base+281,8,[]⟩,⟨base+289,5,[(.write,spot s 864-8,8)]⟩],
   .copy (copyLog base s src dst n),
   .body [⟨base+294,8,[(.read,spot s 864+496,8)]⟩,
   ⟨base+302,8,[(.read,spot s 864+504,8)]⟩,⟨base+310,2,[]⟩]]

theorem words261 (e : Entry os base s) (arm : Armed base s t src dst n 261)
    (g : Route s src dst n) (al : alignedPair dst src) :
    ∃ u, Outer base t (wordsLog261 base s src dst n) u ∧ Moved base s t u src dst n 320 := by
  have h := arm.atSite
  let z261 := t
  have pc261 : z261.rip = base+261 := h.pc
  have sp := h.sp
  have f261 := h.fixed
  have p261 := single261 (s:=z261) (f261.code e) pc261 h.live
  have sp261 : z261.regs.rsp = spot s 864 := sp
  rw [sp261] at p261
  let z269 := op261 z261
  have pc269 : z269.rip = base+269 := by
    change z261.rip+8 = _
    rw [pc261,BitVec.add_assoc];rfl
  have a261 : z261.regs.rsp+496 = spot s 1360 := by
    rw [sp261];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have mem269 : z269.mem = z261.mem.writeSize .q (spot s 1360) (t.regs.rdx) := by
    rw [← a261];rfl
  have d269 : Delta (bottom s) 1360 8 z261.mem.read z269.mem.read := by
    rw [mem269];exact stored _ _ e _ (by decide)
  have f269 : Fixed s z269.mem := f261.next e d269 (by decide)
  have p269 := single269 (s:=z269) (f269.code e) pc269 h.live
  let z273 := op269 z269
  have pc273 : z273.rip = base+273 := by
    change z269.rip+4 = _
    rw [pc269,BitVec.add_assoc];rfl
  have p273 := single273 (s:=z273) (f269.code e) pc273 h.live
  have sp273 : z273.regs.rsp = spot s 864 := sp
  rw [sp273] at p273
  let z281 := op273 z273
  have pc281 : z281.rip = base+281 := by
    change z273.rip+8 = _
    rw [pc273,BitVec.add_assoc];rfl
  have a273 : z273.regs.rsp+504 = spot s 1368 := by
    rw [sp273];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have mem281 : z281.mem = z269.mem.writeSize .q (spot s 1368) (t.regs.rdi+t.regs.rdx) := by
    rw [← a273];rfl
  have d281 : Delta (bottom s) 1368 8 z269.mem.read z281.mem.read := by
    rw [mem281];exact stored _ _ e _ (by decide)
  have f281 : Fixed s z281.mem := f269.next e d281 (by decide)
  have p281 := single281 (s:=z281) (f281.code e) pc281 h.live
  let z289 := op281 z281
  have pc289 : z289.rip = base+289 := by
    change z281.rip+8 = _
    rw [pc281,BitVec.add_assoc];rfl
  let v := invoke s z289 (copyPC base) (base+294)
  have jump := call289 (t:=z289) e f281 pc289 h.live h.sp
  have slot : v.mem = z281.mem.writeSize .q (spot s 856) (base+294) := rfl
  have ds : Delta (bottom s) 856 8 z281.mem.read v.mem.read := by
    rw [slot];exact stored _ _ e _ (by decide)
  have leaf : Leaf base s v src dst n 294 := by
    refine ⟨h.live,h.df,rfl,f281.next e ds (by decide),arm.dest,arm.source,?_,
      read_write_word _ _ _,by decide,rfl,?_⟩
    · rw [wordKept e ds (by decide) (by decide) (by decide),
        wordKept e d281 (by decide) (by decide) (by decide),mem269,read_write_word]
      exact arm.amount
    · change t.regs.rsp+496 = _
      rw [sp];unfold spot atByte;rw [BitVec.add_assoc];rfl
  obtain ⟨mid,run,a,delta⟩ := copyLeaf e leaf g al
  have pair : Delta (bottom s) 1360 16 t.mem.read z281.mem.read :=
    (d269.widen e.area.stack (k:=1360) (l:=16) (by decide) (by decide) (by decide)).trans
      (d281.widen e.area.stack (by decide) (by decide) (by decide))
  have keep : ∀ p, untouched s p → v.mem.read p = t.mem.read p :=
    fun p hp => (ds p hp.1).trans (pair p hp.2)
  let z294 := mid
  have pc294 : z294.rip = base+294 := a.pcEq
  have f294 := a.stable
  have sp := a.sp
  have h := a
  have p294 := single294 (s:=z294) (f294.code e) pc294 h.live
  have sp294 : z294.regs.rsp = spot s 864 := sp
  rw [sp294] at p294
  let z302 := op294 z294
  have pc302 : z302.rip = base+302 := by
    change z294.rip+8 = _
    rw [pc294,BitVec.add_assoc];rfl
  have p302 := single302 (s:=z302) (f294.code e) pc302 h.live
  have sp302 : z302.regs.rsp = spot s 864 := sp
  rw [sp302] at p302
  let z310 := op302 z302
  have pc310 : z310.rip = base+310 := by
    change z302.rip+8 = _
    rw [pc302,BitVec.add_assoc];rfl
  have target : z310.rip+2#64+8#64 = base+320 := by rw [pc310,BitVec.add_assoc,BitVec.add_assoc];rfl
  have skip := single310 (s:=z310) (a.stable.code e) pc310 a.live
    (by rw [target];exact e.codeValid 320 (by decide))
  refine ⟨_,.cons (.body ((p261.trans (p269.trans (p273.trans (p281)))).trans jump))
    (.cons (.copy run) (.cons (.body ((p294.trans (p302)).trans skip)) (.done _))),
    ⟨target,a.live,a.df,a.sp,a.context,a.stable⟩,?_,
    fun p hp off => (delta.frame p off).trans (keep p hp),
    fun i hi => (delta.data i hi).trans (keep _ (g.srcFree _ (inside g.source hi)))⟩
  change mid.mem.readSize .q (mid.regs.rsp+504) = _
  have ptr : mid.regs.rsp+504 = spot s 1368 := by
    rw [sp];unfold spot atByte;rw [BitVec.add_assoc];rfl
  rw [ptr,delta.savedEnd e g,wordKept e ds (by decide) (by decide) (by decide),
    mem281,read_write_word,arm.dest,arm.amount]
  rfl

def wordsLog453 (base : Val) (s : Cpu) (src dst : Val) (n : Nat) : List Segment :=
  [.body [⟨base+453,8,[(.write,spot s 864+496,8)]⟩,
   ⟨base+461,4,[]⟩,
   ⟨base+465,8,[(.write,spot s 864+504,8)]⟩,
   ⟨base+473,8,[]⟩,⟨base+481,5,[(.write,spot s 864-8,8)]⟩],
   .copy (copyLog base s src dst n),
   .body [⟨base+486,8,[(.read,spot s 864+496,8)]⟩,
   ⟨base+494,8,[(.read,spot s 864+504,8)]⟩,⟨base+502,2,[]⟩]]

theorem words453 (e : Entry os base s) (arm : Armed base s t src dst n 453)
    (g : Route s src dst n) (al : alignedPair dst src) :
    ∃ u, Outer base t (wordsLog453 base s src dst n) u ∧ Moved base s t u src dst n 512 := by
  have h := arm.atSite
  let z453 := t
  have pc453 : z453.rip = base+453 := h.pc
  have sp := h.sp
  have f453 := h.fixed
  have p453 := single453 (s:=z453) (f453.code e) pc453 h.live
  have sp453 : z453.regs.rsp = spot s 864 := sp
  rw [sp453] at p453
  let z461 := op453 z453
  have pc461 : z461.rip = base+461 := by
    change z453.rip+8 = _
    rw [pc453,BitVec.add_assoc];rfl
  have a453 : z453.regs.rsp+496 = spot s 1360 := by
    rw [sp453];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have mem461 : z461.mem = z453.mem.writeSize .q (spot s 1360) (t.regs.rdx) := by
    rw [← a453];rfl
  have d461 : Delta (bottom s) 1360 8 z453.mem.read z461.mem.read := by
    rw [mem461];exact stored _ _ e _ (by decide)
  have f461 : Fixed s z461.mem := f453.next e d461 (by decide)
  have p461 := single461 (s:=z461) (f461.code e) pc461 h.live
  let z465 := op461 z461
  have pc465 : z465.rip = base+465 := by
    change z461.rip+4 = _
    rw [pc461,BitVec.add_assoc];rfl
  have p465 := single465 (s:=z465) (f461.code e) pc465 h.live
  have sp465 : z465.regs.rsp = spot s 864 := sp
  rw [sp465] at p465
  let z473 := op465 z465
  have pc473 : z473.rip = base+473 := by
    change z465.rip+8 = _
    rw [pc465,BitVec.add_assoc];rfl
  have a465 : z465.regs.rsp+504 = spot s 1368 := by
    rw [sp465];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have mem473 : z473.mem = z461.mem.writeSize .q (spot s 1368) (t.regs.rdi+t.regs.rdx) := by
    rw [← a465];rfl
  have d473 : Delta (bottom s) 1368 8 z461.mem.read z473.mem.read := by
    rw [mem473];exact stored _ _ e _ (by decide)
  have f473 : Fixed s z473.mem := f461.next e d473 (by decide)
  have p473 := single473 (s:=z473) (f473.code e) pc473 h.live
  let z481 := op473 z473
  have pc481 : z481.rip = base+481 := by
    change z473.rip+8 = _
    rw [pc473,BitVec.add_assoc];rfl
  let v := invoke s z481 (copyPC base) (base+486)
  have jump := call481 (t:=z481) e f473 pc481 h.live h.sp
  have slot : v.mem = z473.mem.writeSize .q (spot s 856) (base+486) := rfl
  have ds : Delta (bottom s) 856 8 z473.mem.read v.mem.read := by
    rw [slot];exact stored _ _ e _ (by decide)
  have leaf : Leaf base s v src dst n 486 := by
    refine ⟨h.live,h.df,rfl,f473.next e ds (by decide),arm.dest,arm.source,?_,
      read_write_word _ _ _,by decide,rfl,?_⟩
    · rw [wordKept e ds (by decide) (by decide) (by decide),
        wordKept e d473 (by decide) (by decide) (by decide),mem461,read_write_word]
      exact arm.amount
    · change t.regs.rsp+496 = _
      rw [sp];unfold spot atByte;rw [BitVec.add_assoc];rfl
  obtain ⟨mid,run,a,delta⟩ := copyLeaf e leaf g al
  have pair : Delta (bottom s) 1360 16 t.mem.read z473.mem.read :=
    (d461.widen e.area.stack (k:=1360) (l:=16) (by decide) (by decide) (by decide)).trans
      (d473.widen e.area.stack (by decide) (by decide) (by decide))
  have keep : ∀ p, untouched s p → v.mem.read p = t.mem.read p :=
    fun p hp => (ds p hp.1).trans (pair p hp.2)
  let z486 := mid
  have pc486 : z486.rip = base+486 := a.pcEq
  have f486 := a.stable
  have sp := a.sp
  have h := a
  have p486 := single486 (s:=z486) (f486.code e) pc486 h.live
  have sp486 : z486.regs.rsp = spot s 864 := sp
  rw [sp486] at p486
  let z494 := op486 z486
  have pc494 : z494.rip = base+494 := by
    change z486.rip+8 = _
    rw [pc486,BitVec.add_assoc];rfl
  have p494 := single494 (s:=z494) (f486.code e) pc494 h.live
  have sp494 : z494.regs.rsp = spot s 864 := sp
  rw [sp494] at p494
  let z502 := op494 z494
  have pc502 : z502.rip = base+502 := by
    change z494.rip+8 = _
    rw [pc494,BitVec.add_assoc];rfl
  have target : z502.rip+2#64+8#64 = base+512 := by rw [pc502,BitVec.add_assoc,BitVec.add_assoc];rfl
  have skip := single502 (s:=z502) (a.stable.code e) pc502 a.live
    (by rw [target];exact e.codeValid 512 (by decide))
  refine ⟨_,.cons (.body ((p453.trans (p461.trans (p465.trans (p473)))).trans jump))
    (.cons (.copy run) (.cons (.body ((p486.trans (p494)).trans skip)) (.done _))),
    ⟨target,a.live,a.df,a.sp,a.context,a.stable⟩,?_,
    fun p hp off => (delta.frame p off).trans (keep p hp),
    fun i hi => (delta.data i hi).trans (keep _ (g.srcFree _ (inside g.source hi)))⟩
  change mid.mem.readSize .q (mid.regs.rsp+504) = _
  have ptr : mid.regs.rsp+504 = spot s 1368 := by
    rw [sp];unfold spot atByte;rw [BitVec.add_assoc];rfl
  rw [ptr,delta.savedEnd e g,wordKept e ds (by decide) (by decide) (by decide),
    mem473,read_write_word,arm.dest,arm.amount]
  rfl

end Quic.ExpandLabel.X86_64
