import Proofs.QuicHkdfExtractX86Zero
import Proofs.QuicHkdfExtractX86Rep
import Proofs.QuicSendVNAlign

namespace Quic.HkdfExtract.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.HkdfExtract.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

open Quic.SendVN (alignedPair pairZero)

theorem flagEq (x y : Val) (f : Flags) (b : Bool) :
    Cc.ne.eval (Flags.logic .b ((x ||| y) &&& 7) b f) = !decide (alignedPair x y) := by
  simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,BitVec.and_assoc]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq]
  exact pairZero x y

theorem zeroFlag (x : Val) (f : Flags) (b : Bool) :
    Cc.e.eval (Flags.logic .q x b f) = decide (x = 0) := by
  simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,allOnes]
  exact Bool.eq_iff_iff.mpr (by rw [beq_iff_eq,decide_eq_true_eq])

structure Armed (base : Val) (s t : Cpu) (src : Val) (k pc : Nat) : Prop where
  atSite : At base s t pc
  dest : t.regs.rdi = spot s k
  source : t.regs.rsi = src
  amount : t.regs.rdx = 32

def testLog139 (base : Val) : List Event := [⟨base+139,3,[]⟩,⟨base+142,2,[]⟩]

theorem test139Present (e : Entry os base s) (h : At base s t 139)
    (arg : s.regs.rdi ≠ 0) :
    ∃ u, Path base t (testLog139 base) u ∧ At base s u 144 ∧ u.mem = t.mem := by
  have code := h.fixed.code e
  have pc : t.rip = base+139 := h.pc
  have step := single139 code pc h.live
  let v := op139 t
  have here : v.rip = base+142 := by
    change t.rip+3 = _
    rw [pc,BitVec.add_assoc];rfl
  have flag : Cc.e.eval v.flags = false := by
    change Cc.e.eval (Flags.logic .q t.regs.rbx t.undefBit.1 t.flags) = _
    rw [zeroFlag,h.salt];simp only [decide_eq_false arg]
  have target : v.rip+2#64 = base+144 := by rw [here,BitVec.add_assoc];rfl
  have jump := single142No (s:=v) code here h.live flag
  exact ⟨_,step.trans jump,⟨target,h.live,h.df,h.sp,h.salt,h.ikm,h.dst,h.fixed⟩,rfl⟩

theorem test139Null (e : Entry os base s) (h : At base s t 139)
    (arg : s.regs.rdi = 0) :
    ∃ u, Path base t (testLog139 base) u ∧ At base s u 227 ∧ u.mem = t.mem := by
  have code := h.fixed.code e
  have pc : t.rip = base+139 := h.pc
  have step := single139 code pc h.live
  let v := op139 t
  have here : v.rip = base+142 := by
    change t.rip+3 = _
    rw [pc,BitVec.add_assoc];rfl
  have flag : Cc.e.eval v.flags = true := by
    change Cc.e.eval (Flags.logic .q t.regs.rbx t.undefBit.1 t.flags) = _
    rw [zeroFlag,h.salt];simp only [decide_eq_true arg]
  have target : v.rip+2#64+83#64 = base+227 := by rw [here,BitVec.add_assoc,BitVec.add_assoc];rfl
  have jump := single142Yes (s:=v) code here h.live flag (by rw [target];exact e.codeValid 227 (by decide))
  exact ⟨_,step.trans jump,⟨target,h.live,h.df,h.sp,h.salt,h.ikm,h.dst,h.fixed⟩,rfl⟩

def checkLog144 (base : Val) : List Event :=
  [⟨base+144,5,[]⟩,
   ⟨base+149,3,[]⟩,
   ⟨base+152,5,[]⟩,
   ⟨base+157,3,[]⟩,
   ⟨base+160,3,[]⟩,
   ⟨base+163,3,[]⟩,⟨base+166,2,[]⟩]

theorem check144Words (e : Entry os base s) (h : At base s t 144)
    (al : s.regs.rdi.toNat%8 = 0) :
    ∃ u, Path base t (checkLog144 base) u ∧ Armed base s u s.regs.rdi 904 168 ∧ u.mem = t.mem := by
  let z144 := t
  have pc144 : z144.rip = base+144 := h.pc
  have f144 := h.fixed
  have p144 := single144 (s:=z144) (f144.code e) pc144 h.live
  let z149 := op144 z144
  have pc149 : z149.rip = base+149 := by
    change z144.rip+5 = _
    rw [pc144,BitVec.add_assoc];rfl
  have p149 := single149 (s:=z149) (f144.code e) pc149 h.live
  let z152 := op149 z149
  have pc152 : z152.rip = base+152 := by
    change z149.rip+3 = _
    rw [pc149,BitVec.add_assoc];rfl
  have p152 := single152 (s:=z152) (f144.code e) pc152 h.live
  let z157 := op152 z152
  have pc157 : z157.rip = base+157 := by
    change z152.rip+5 = _
    rw [pc152,BitVec.add_assoc];rfl
  have p157 := single157 (s:=z157) (f144.code e) pc157 h.live
  let z160 := op157 z157
  have pc160 : z160.rip = base+160 := by
    change z157.rip+3 = _
    rw [pc157,BitVec.add_assoc];rfl
  have p160 := single160 (s:=z160) (f144.code e) pc160 h.live
  let z163 := op160 z160
  have pc163 : z163.rip = base+163 := by
    change z160.rip+3 = _
    rw [pc160,BitVec.add_assoc];rfl
  have p163 := single163 (s:=z163) (f144.code e) pc163 h.live
  let z166 := op163 z163
  have pc166 : z166.rip = base+166 := by
    change z163.rip+3 = _
    rw [pc163,BitVec.add_assoc];rfl
  have addr : t.regs.rsp+56 = spot s 904 := by
    rw [h.sp];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have flag : Cc.ne.eval z166.flags = false := by
    change Cc.ne.eval (Flags.logic .b (((t.regs.rsp+56) ||| t.regs.rbx) &&& 7) z163.undefBit.1 z163.flags) = _
    rw [flagEq,addr,h.salt]
    have ha : (spot s 904).toNat%8 = 0 := e.area.stack.mod8 (by decide) (by decide)
    simp [alignedPair,ha,al]
  have target : z166.rip+2#64 = base+168 := by rw [pc166,BitVec.add_assoc];rfl
  have jump := single166No (s:=z166) (h.fixed.code e) pc166 h.live flag
  exact ⟨_,(p144.trans (p149.trans (p152.trans (p157.trans (p160.trans (p163)))))).trans jump,
    ⟨⟨target,h.live,h.df,h.sp,h.salt,h.ikm,h.dst,h.fixed⟩,addr,h.salt,rfl⟩,rfl⟩

theorem check144Bytes (e : Entry os base s) (h : At base s t 144)
    (al : s.regs.rdi.toNat%8 ≠ 0) :
    ∃ u, Path base t (checkLog144 base) u ∧ Armed base s u s.regs.rdi 904 219 ∧ u.mem = t.mem := by
  let z144 := t
  have pc144 : z144.rip = base+144 := h.pc
  have f144 := h.fixed
  have p144 := single144 (s:=z144) (f144.code e) pc144 h.live
  let z149 := op144 z144
  have pc149 : z149.rip = base+149 := by
    change z144.rip+5 = _
    rw [pc144,BitVec.add_assoc];rfl
  have p149 := single149 (s:=z149) (f144.code e) pc149 h.live
  let z152 := op149 z149
  have pc152 : z152.rip = base+152 := by
    change z149.rip+3 = _
    rw [pc149,BitVec.add_assoc];rfl
  have p152 := single152 (s:=z152) (f144.code e) pc152 h.live
  let z157 := op152 z152
  have pc157 : z157.rip = base+157 := by
    change z152.rip+5 = _
    rw [pc152,BitVec.add_assoc];rfl
  have p157 := single157 (s:=z157) (f144.code e) pc157 h.live
  let z160 := op157 z157
  have pc160 : z160.rip = base+160 := by
    change z157.rip+3 = _
    rw [pc157,BitVec.add_assoc];rfl
  have p160 := single160 (s:=z160) (f144.code e) pc160 h.live
  let z163 := op160 z160
  have pc163 : z163.rip = base+163 := by
    change z160.rip+3 = _
    rw [pc160,BitVec.add_assoc];rfl
  have p163 := single163 (s:=z163) (f144.code e) pc163 h.live
  let z166 := op163 z163
  have pc166 : z166.rip = base+166 := by
    change z163.rip+3 = _
    rw [pc163,BitVec.add_assoc];rfl
  have addr : t.regs.rsp+56 = spot s 904 := by
    rw [h.sp];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have flag : Cc.ne.eval z166.flags = true := by
    change Cc.ne.eval (Flags.logic .b (((t.regs.rsp+56) ||| t.regs.rbx) &&& 7) z163.undefBit.1 z163.flags) = _
    rw [flagEq,addr,h.salt]
    have ha : (spot s 904).toNat%8 = 0 := e.area.stack.mod8 (by decide) (by decide)
    simp [alignedPair,ha,al]
  have target : z166.rip+2#64+51#64 = base+219 := by rw [pc166,BitVec.add_assoc,BitVec.add_assoc];rfl
  have jump := single166Yes (s:=z166) (h.fixed.code e) pc166 h.live flag (by rw [target];exact e.codeValid 219 (by decide))
  exact ⟨_,(p144.trans (p149.trans (p152.trans (p157.trans (p160.trans (p163)))))).trans jump,
    ⟨⟨target,h.live,h.df,h.sp,h.salt,h.ikm,h.dst,h.fixed⟩,addr,h.salt,rfl⟩,rfl⟩

def testLog227 (base : Val) : List Event := [⟨base+227,3,[]⟩,⟨base+230,2,[]⟩]

theorem test227Present (e : Entry os base s) (h : At base s t 227)
    (arg : s.regs.rsi ≠ 0) :
    ∃ u, Path base t (testLog227 base) u ∧ At base s u 232 ∧ u.mem = t.mem := by
  have code := h.fixed.code e
  have pc : t.rip = base+227 := h.pc
  have step := single227 code pc h.live
  let v := op227 t
  have here : v.rip = base+230 := by
    change t.rip+3 = _
    rw [pc,BitVec.add_assoc];rfl
  have flag : Cc.e.eval v.flags = false := by
    change Cc.e.eval (Flags.logic .q t.regs.rbp t.undefBit.1 t.flags) = _
    rw [zeroFlag,h.ikm];simp only [decide_eq_false arg]
  have target : v.rip+2#64 = base+232 := by rw [here,BitVec.add_assoc];rfl
  have jump := single230No (s:=v) code here h.live flag
  exact ⟨_,step.trans jump,⟨target,h.live,h.df,h.sp,h.salt,h.ikm,h.dst,h.fixed⟩,rfl⟩

theorem test227Null (e : Entry os base s) (h : At base s t 227)
    (arg : s.regs.rsi = 0) :
    ∃ u, Path base t (testLog227 base) u ∧ At base s u 315 ∧ u.mem = t.mem := by
  have code := h.fixed.code e
  have pc : t.rip = base+227 := h.pc
  have step := single227 code pc h.live
  let v := op227 t
  have here : v.rip = base+230 := by
    change t.rip+3 = _
    rw [pc,BitVec.add_assoc];rfl
  have flag : Cc.e.eval v.flags = true := by
    change Cc.e.eval (Flags.logic .q t.regs.rbp t.undefBit.1 t.flags) = _
    rw [zeroFlag,h.ikm];simp only [decide_eq_true arg]
  have target : v.rip+2#64+83#64 = base+315 := by rw [here,BitVec.add_assoc,BitVec.add_assoc];rfl
  have jump := single230Yes (s:=v) code here h.live flag (by rw [target];exact e.codeValid 315 (by decide))
  exact ⟨_,step.trans jump,⟨target,h.live,h.df,h.sp,h.salt,h.ikm,h.dst,h.fixed⟩,rfl⟩

def checkLog232 (base : Val) : List Event :=
  [⟨base+232,5,[]⟩,
   ⟨base+237,3,[]⟩,
   ⟨base+240,5,[]⟩,
   ⟨base+245,3,[]⟩,
   ⟨base+248,3,[]⟩,
   ⟨base+251,3,[]⟩,⟨base+254,2,[]⟩]

theorem check232Words (e : Entry os base s) (h : At base s t 232)
    (al : s.regs.rsi.toNat%8 = 0) :
    ∃ u, Path base t (checkLog232 base) u ∧ Armed base s u s.regs.rsi 960 256 ∧ u.mem = t.mem := by
  let z232 := t
  have pc232 : z232.rip = base+232 := h.pc
  have f232 := h.fixed
  have p232 := single232 (s:=z232) (f232.code e) pc232 h.live
  let z237 := op232 z232
  have pc237 : z237.rip = base+237 := by
    change z232.rip+5 = _
    rw [pc232,BitVec.add_assoc];rfl
  have p237 := single237 (s:=z237) (f232.code e) pc237 h.live
  let z240 := op237 z237
  have pc240 : z240.rip = base+240 := by
    change z237.rip+3 = _
    rw [pc237,BitVec.add_assoc];rfl
  have p240 := single240 (s:=z240) (f232.code e) pc240 h.live
  let z245 := op240 z240
  have pc245 : z245.rip = base+245 := by
    change z240.rip+5 = _
    rw [pc240,BitVec.add_assoc];rfl
  have p245 := single245 (s:=z245) (f232.code e) pc245 h.live
  let z248 := op245 z245
  have pc248 : z248.rip = base+248 := by
    change z245.rip+3 = _
    rw [pc245,BitVec.add_assoc];rfl
  have p248 := single248 (s:=z248) (f232.code e) pc248 h.live
  let z251 := op248 z248
  have pc251 : z251.rip = base+251 := by
    change z248.rip+3 = _
    rw [pc248,BitVec.add_assoc];rfl
  have p251 := single251 (s:=z251) (f232.code e) pc251 h.live
  let z254 := op251 z251
  have pc254 : z254.rip = base+254 := by
    change z251.rip+3 = _
    rw [pc251,BitVec.add_assoc];rfl
  have addr : t.regs.rsp+112 = spot s 960 := by
    rw [h.sp];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have flag : Cc.ne.eval z254.flags = false := by
    change Cc.ne.eval (Flags.logic .b (((t.regs.rsp+112) ||| t.regs.rbp) &&& 7) z251.undefBit.1 z251.flags) = _
    rw [flagEq,addr,h.ikm]
    have ha : (spot s 960).toNat%8 = 0 := e.area.stack.mod8 (by decide) (by decide)
    simp [alignedPair,ha,al]
  have target : z254.rip+2#64 = base+256 := by rw [pc254,BitVec.add_assoc];rfl
  have jump := single254No (s:=z254) (h.fixed.code e) pc254 h.live flag
  exact ⟨_,(p232.trans (p237.trans (p240.trans (p245.trans (p248.trans (p251)))))).trans jump,
    ⟨⟨target,h.live,h.df,h.sp,h.salt,h.ikm,h.dst,h.fixed⟩,addr,h.ikm,rfl⟩,rfl⟩

theorem check232Bytes (e : Entry os base s) (h : At base s t 232)
    (al : s.regs.rsi.toNat%8 ≠ 0) :
    ∃ u, Path base t (checkLog232 base) u ∧ Armed base s u s.regs.rsi 960 307 ∧ u.mem = t.mem := by
  let z232 := t
  have pc232 : z232.rip = base+232 := h.pc
  have f232 := h.fixed
  have p232 := single232 (s:=z232) (f232.code e) pc232 h.live
  let z237 := op232 z232
  have pc237 : z237.rip = base+237 := by
    change z232.rip+5 = _
    rw [pc232,BitVec.add_assoc];rfl
  have p237 := single237 (s:=z237) (f232.code e) pc237 h.live
  let z240 := op237 z237
  have pc240 : z240.rip = base+240 := by
    change z237.rip+3 = _
    rw [pc237,BitVec.add_assoc];rfl
  have p240 := single240 (s:=z240) (f232.code e) pc240 h.live
  let z245 := op240 z240
  have pc245 : z245.rip = base+245 := by
    change z240.rip+5 = _
    rw [pc240,BitVec.add_assoc];rfl
  have p245 := single245 (s:=z245) (f232.code e) pc245 h.live
  let z248 := op245 z245
  have pc248 : z248.rip = base+248 := by
    change z245.rip+3 = _
    rw [pc245,BitVec.add_assoc];rfl
  have p248 := single248 (s:=z248) (f232.code e) pc248 h.live
  let z251 := op248 z248
  have pc251 : z251.rip = base+251 := by
    change z248.rip+3 = _
    rw [pc248,BitVec.add_assoc];rfl
  have p251 := single251 (s:=z251) (f232.code e) pc251 h.live
  let z254 := op251 z251
  have pc254 : z254.rip = base+254 := by
    change z251.rip+3 = _
    rw [pc251,BitVec.add_assoc];rfl
  have addr : t.regs.rsp+112 = spot s 960 := by
    rw [h.sp];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have flag : Cc.ne.eval z254.flags = true := by
    change Cc.ne.eval (Flags.logic .b (((t.regs.rsp+112) ||| t.regs.rbp) &&& 7) z251.undefBit.1 z251.flags) = _
    rw [flagEq,addr,h.ikm]
    have ha : (spot s 960).toNat%8 = 0 := e.area.stack.mod8 (by decide) (by decide)
    simp [alignedPair,ha,al]
  have target : z254.rip+2#64+51#64 = base+307 := by rw [pc254,BitVec.add_assoc,BitVec.add_assoc];rfl
  have jump := single254Yes (s:=z254) (h.fixed.code e) pc254 h.live flag (by rw [target];exact e.codeValid 307 (by decide))
  exact ⟨_,(p232.trans (p237.trans (p240.trans (p245.trans (p248.trans (p251)))))).trans jump,
    ⟨⟨target,h.live,h.df,h.sp,h.salt,h.ikm,h.dst,h.fixed⟩,addr,h.ikm,rfl⟩,rfl⟩

end Quic.HkdfExtract.X86_64
