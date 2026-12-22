import Proofs.QuicExpandLabelX86Move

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

open Quic.SendVN (alignedPair pairZero)

theorem flagEq (x y : Val) (f : Flags) (b : Bool) :
    Cc.ne.eval (Flags.logic .b ((x ||| y) &&& 7) b f) = !decide (alignedPair x y) := by
  simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,BitVec.and_assoc]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq]
  exact pairZero x y

def checkLog163 (base : Val) : List Event :=
  [⟨base+163,3,[]⟩,
   ⟨base+166,3,[]⟩,
   ⟨base+169,3,[]⟩,⟨base+172,2,[]⟩]

theorem check163Words (e : Entry os base s) (arm : Armed base s t src dst n 163)
    (al : alignedPair dst src) :
    ∃ u, Path base t (checkLog163 base) u ∧ Armed base s u src dst n 174 ∧
      u.mem = t.mem ∧ u.regs.r13 = t.regs.r13 := by
  have h := arm.atSite
  let z163 := t
  have pc163 : z163.rip = base+163 := h.pc
  have f163 := h.fixed
  have p163 := single163 (s:=z163) (f163.code e) pc163 h.live
  let z166 := op163 z163
  have pc166 : z166.rip = base+166 := by
    change z163.rip+3 = _
    rw [pc163,BitVec.add_assoc];rfl
  have p166 := single166 (s:=z166) (f163.code e) pc166 h.live
  let z169 := op166 z166
  have pc169 : z169.rip = base+169 := by
    change z166.rip+3 = _
    rw [pc166,BitVec.add_assoc];rfl
  have p169 := single169 (s:=z169) (f163.code e) pc169 h.live
  let z172 := op169 z169
  have pc172 : z172.rip = base+172 := by
    change z169.rip+3 = _
    rw [pc169,BitVec.add_assoc];rfl
  have flag : Cc.ne.eval z172.flags = false := by
    change Cc.ne.eval (Flags.logic .b ((t.regs.rdi ||| t.regs.rsi) &&& 7) z169.undefBit.1 z169.flags) = _
    rw [flagEq,arm.dest,arm.source]
    simp [al]
  have target : z172.rip+2#64 = base+174 := by rw [pc172,BitVec.add_assoc];rfl
  have jump := single172No (s:=z172) (h.fixed.code e) pc172 h.live flag
  exact ⟨_,(p163.trans (p166.trans (p169))).trans jump,
    ⟨⟨target,h.live,h.df,h.sp,h.fixed⟩,arm.dest,arm.source,arm.amount⟩,rfl,rfl⟩

theorem check163Bytes (e : Entry os base s) (arm : Armed base s t src dst n 163)
    (al : ¬ alignedPair dst src) :
    ∃ u, Path base t (checkLog163 base) u ∧ Armed base s u src dst n 225 ∧
      u.mem = t.mem ∧ u.regs.r13 = t.regs.r13 := by
  have h := arm.atSite
  let z163 := t
  have pc163 : z163.rip = base+163 := h.pc
  have f163 := h.fixed
  have p163 := single163 (s:=z163) (f163.code e) pc163 h.live
  let z166 := op163 z163
  have pc166 : z166.rip = base+166 := by
    change z163.rip+3 = _
    rw [pc163,BitVec.add_assoc];rfl
  have p166 := single166 (s:=z166) (f163.code e) pc166 h.live
  let z169 := op166 z166
  have pc169 : z169.rip = base+169 := by
    change z166.rip+3 = _
    rw [pc166,BitVec.add_assoc];rfl
  have p169 := single169 (s:=z169) (f163.code e) pc169 h.live
  let z172 := op169 z169
  have pc172 : z172.rip = base+172 := by
    change z169.rip+3 = _
    rw [pc169,BitVec.add_assoc];rfl
  have flag : Cc.ne.eval z172.flags = true := by
    change Cc.ne.eval (Flags.logic .b ((t.regs.rdi ||| t.regs.rsi) &&& 7) z169.undefBit.1 z169.flags) = _
    rw [flagEq,arm.dest,arm.source]
    simp [al]
  have target : z172.rip+2#64+51#64 = base+225 := by rw [pc172,BitVec.add_assoc,BitVec.add_assoc];rfl
  have jump := single172Yes (s:=z172) (h.fixed.code e) pc172 h.live flag (by rw [target];exact e.codeValid 225 (by decide))
  exact ⟨_,(p163.trans (p166.trans (p169))).trans jump,
    ⟨⟨target,h.live,h.df,h.sp,h.fixed⟩,arm.dest,arm.source,arm.amount⟩,rfl,rfl⟩

def checkLog250 (base : Val) : List Event :=
  [⟨base+250,3,[]⟩,
   ⟨base+253,3,[]⟩,
   ⟨base+256,3,[]⟩,⟨base+259,2,[]⟩]

theorem check250Words (e : Entry os base s) (arm : Armed base s t src dst n 250)
    (al : alignedPair dst src) :
    ∃ u, Path base t (checkLog250 base) u ∧ Armed base s u src dst n 261 ∧
      u.mem = t.mem ∧ u.regs.r13 = t.regs.r13 := by
  have h := arm.atSite
  let z250 := t
  have pc250 : z250.rip = base+250 := h.pc
  have f250 := h.fixed
  have p250 := single250 (s:=z250) (f250.code e) pc250 h.live
  let z253 := op250 z250
  have pc253 : z253.rip = base+253 := by
    change z250.rip+3 = _
    rw [pc250,BitVec.add_assoc];rfl
  have p253 := single253 (s:=z253) (f250.code e) pc253 h.live
  let z256 := op253 z253
  have pc256 : z256.rip = base+256 := by
    change z253.rip+3 = _
    rw [pc253,BitVec.add_assoc];rfl
  have p256 := single256 (s:=z256) (f250.code e) pc256 h.live
  let z259 := op256 z256
  have pc259 : z259.rip = base+259 := by
    change z256.rip+3 = _
    rw [pc256,BitVec.add_assoc];rfl
  have flag : Cc.ne.eval z259.flags = false := by
    change Cc.ne.eval (Flags.logic .b ((t.regs.rdi ||| t.regs.rsi) &&& 7) z256.undefBit.1 z256.flags) = _
    rw [flagEq,arm.dest,arm.source]
    simp [al]
  have target : z259.rip+2#64 = base+261 := by rw [pc259,BitVec.add_assoc];rfl
  have jump := single259No (s:=z259) (h.fixed.code e) pc259 h.live flag
  exact ⟨_,(p250.trans (p253.trans (p256))).trans jump,
    ⟨⟨target,h.live,h.df,h.sp,h.fixed⟩,arm.dest,arm.source,arm.amount⟩,rfl,rfl⟩

theorem check250Bytes (e : Entry os base s) (arm : Armed base s t src dst n 250)
    (al : ¬ alignedPair dst src) :
    ∃ u, Path base t (checkLog250 base) u ∧ Armed base s u src dst n 312 ∧
      u.mem = t.mem ∧ u.regs.r13 = t.regs.r13 := by
  have h := arm.atSite
  let z250 := t
  have pc250 : z250.rip = base+250 := h.pc
  have f250 := h.fixed
  have p250 := single250 (s:=z250) (f250.code e) pc250 h.live
  let z253 := op250 z250
  have pc253 : z253.rip = base+253 := by
    change z250.rip+3 = _
    rw [pc250,BitVec.add_assoc];rfl
  have p253 := single253 (s:=z253) (f250.code e) pc253 h.live
  let z256 := op253 z253
  have pc256 : z256.rip = base+256 := by
    change z253.rip+3 = _
    rw [pc253,BitVec.add_assoc];rfl
  have p256 := single256 (s:=z256) (f250.code e) pc256 h.live
  let z259 := op256 z256
  have pc259 : z259.rip = base+259 := by
    change z256.rip+3 = _
    rw [pc256,BitVec.add_assoc];rfl
  have flag : Cc.ne.eval z259.flags = true := by
    change Cc.ne.eval (Flags.logic .b ((t.regs.rdi ||| t.regs.rsi) &&& 7) z256.undefBit.1 z256.flags) = _
    rw [flagEq,arm.dest,arm.source]
    simp [al]
  have target : z259.rip+2#64+51#64 = base+312 := by rw [pc259,BitVec.add_assoc,BitVec.add_assoc];rfl
  have jump := single259Yes (s:=z259) (h.fixed.code e) pc259 h.live flag (by rw [target];exact e.codeValid 312 (by decide))
  exact ⟨_,(p250.trans (p253.trans (p256))).trans jump,
    ⟨⟨target,h.live,h.df,h.sp,h.fixed⟩,arm.dest,arm.source,arm.amount⟩,rfl,rfl⟩

def checkLog442 (base : Val) : List Event :=
  [⟨base+442,3,[]⟩,
   ⟨base+445,3,[]⟩,
   ⟨base+448,3,[]⟩,⟨base+451,2,[]⟩]

theorem check442Words (e : Entry os base s) (arm : Armed base s t src dst n 442)
    (al : alignedPair dst src) :
    ∃ u, Path base t (checkLog442 base) u ∧ Armed base s u src dst n 453 ∧
      u.mem = t.mem ∧ u.regs.r13 = t.regs.r13 := by
  have h := arm.atSite
  let z442 := t
  have pc442 : z442.rip = base+442 := h.pc
  have f442 := h.fixed
  have p442 := single442 (s:=z442) (f442.code e) pc442 h.live
  let z445 := op442 z442
  have pc445 : z445.rip = base+445 := by
    change z442.rip+3 = _
    rw [pc442,BitVec.add_assoc];rfl
  have p445 := single445 (s:=z445) (f442.code e) pc445 h.live
  let z448 := op445 z445
  have pc448 : z448.rip = base+448 := by
    change z445.rip+3 = _
    rw [pc445,BitVec.add_assoc];rfl
  have p448 := single448 (s:=z448) (f442.code e) pc448 h.live
  let z451 := op448 z448
  have pc451 : z451.rip = base+451 := by
    change z448.rip+3 = _
    rw [pc448,BitVec.add_assoc];rfl
  have flag : Cc.ne.eval z451.flags = false := by
    change Cc.ne.eval (Flags.logic .b ((t.regs.rdi ||| t.regs.rsi) &&& 7) z448.undefBit.1 z448.flags) = _
    rw [flagEq,arm.dest,arm.source]
    simp [al]
  have target : z451.rip+2#64 = base+453 := by rw [pc451,BitVec.add_assoc];rfl
  have jump := single451No (s:=z451) (h.fixed.code e) pc451 h.live flag
  exact ⟨_,(p442.trans (p445.trans (p448))).trans jump,
    ⟨⟨target,h.live,h.df,h.sp,h.fixed⟩,arm.dest,arm.source,arm.amount⟩,rfl,rfl⟩

theorem check442Bytes (e : Entry os base s) (arm : Armed base s t src dst n 442)
    (al : ¬ alignedPair dst src) :
    ∃ u, Path base t (checkLog442 base) u ∧ Armed base s u src dst n 504 ∧
      u.mem = t.mem ∧ u.regs.r13 = t.regs.r13 := by
  have h := arm.atSite
  let z442 := t
  have pc442 : z442.rip = base+442 := h.pc
  have f442 := h.fixed
  have p442 := single442 (s:=z442) (f442.code e) pc442 h.live
  let z445 := op442 z442
  have pc445 : z445.rip = base+445 := by
    change z442.rip+3 = _
    rw [pc442,BitVec.add_assoc];rfl
  have p445 := single445 (s:=z445) (f442.code e) pc445 h.live
  let z448 := op445 z445
  have pc448 : z448.rip = base+448 := by
    change z445.rip+3 = _
    rw [pc445,BitVec.add_assoc];rfl
  have p448 := single448 (s:=z448) (f442.code e) pc448 h.live
  let z451 := op448 z448
  have pc451 : z451.rip = base+451 := by
    change z448.rip+3 = _
    rw [pc448,BitVec.add_assoc];rfl
  have flag : Cc.ne.eval z451.flags = true := by
    change Cc.ne.eval (Flags.logic .b ((t.regs.rdi ||| t.regs.rsi) &&& 7) z448.undefBit.1 z448.flags) = _
    rw [flagEq,arm.dest,arm.source]
    simp [al]
  have target : z451.rip+2#64+51#64 = base+504 := by rw [pc451,BitVec.add_assoc,BitVec.add_assoc];rfl
  have jump := single451Yes (s:=z451) (h.fixed.code e) pc451 h.live flag (by rw [target];exact e.codeValid 504 (by decide))
  exact ⟨_,(p442.trans (p445.trans (p448))).trans jump,
    ⟨⟨target,h.live,h.df,h.sp,h.fixed⟩,arm.dest,arm.source,arm.amount⟩,rfl,rfl⟩

end Quic.ExpandLabel.X86_64
