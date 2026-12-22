import Proofs.QuicSendVNAlign
import Proofs.QuicSendVNX86Copy
namespace Quic.SendVN.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.SendVN.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}

theorem flagEq (x y : Val) (f : Flags) (b : Bool) :
    Cc.ne.eval (Flags.logic .b ((x ||| y) &&& 7) b f) = !decide (alignedPair x y) := by
  simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,BitVec.and_assoc]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq]
  exact pairZero x y

variable {before : View}

def testLog (base : Val) (i : Nat) : List Event :=
  [⟨offset base i,3,[]⟩,⟨offset base (i+3),3,[]⟩,⟨offset base (i+6),3,[]⟩,⟨offset base (i+9),2,[]⟩]

structure Tested (base : Val) (s t u : Cpu) (off : Nat) (before : View) : Prop where
  atSite : At base s u off before
  src : u.regs.rsi = t.regs.rsi
  dst : u.regs.rdi = t.regs.rdi
  count : u.regs.rdx = t.regs.rdx
  same : u.mem = t.mem

theorem aligned119 (e : Entry os base s) (h : At base s t 119 before)
    (al : alignedPair t.regs.rdi t.regs.rsi) :
    ∃ u, Path base t (testLog base 119) u ∧ Tested base s t u 130 before := by
  let z119 := t
  have pc119 : z119.rip = base+119 := h.pc
  have code := h.ready.stable.code e
  have p119 := single119 (s:=z119) code pc119 h.live
  let z122 := op119 z119
  have pc122 : z122.rip = base+122 := by
    change z119.rip+3 = _
    rw [pc119,BitVec.add_assoc];rfl
  have p122 := single122 (s:=z122) code pc122 h.live
  let z125 := op122 z122
  have pc125 : z125.rip = base+125 := by
    change z122.rip+3 = _
    rw [pc122,BitVec.add_assoc];rfl
  have p125 := single125 (s:=z125) code pc125 h.live
  let z128 := op125 z125
  have pc128 : z128.rip = base+128 := by
    change z125.rip+3 = _
    rw [pc125,BitVec.add_assoc];rfl
  have path := p119.trans (p122.trans (p125))
  have flag : Cc.ne.eval z128.flags = false := by
    change Cc.ne.eval (Flags.logic .b ((t.regs.rdi ||| t.regs.rsi) &&& 7) z125.undefBit.1 z125.flags) = _
    rw [flagEq];simp [al]
  have target : z128.rip+2#64 = base+130 := by rw [pc128,BitVec.add_assoc];rfl
  have branch := single128No (s:=z128) code pc128 h.live flag
  exact ⟨_,path.trans branch,⟨⟨target,h.live,h.df,h.sp,h.bp,h.event,h.size,h.scratch,h.node,h.ready⟩,
    rfl,rfl,rfl,rfl⟩⟩

theorem unaligned231 (e : Entry os base s) (h : At base s t 231 before)
    (al : ¬alignedPair t.regs.rdi t.regs.rsi) :
    ∃ u, Path base t (testLog base 231) u ∧ Tested base s t u 278 before := by
  let z231 := t
  have pc231 : z231.rip = base+231 := h.pc
  have code := h.ready.stable.code e
  have p231 := single231 (s:=z231) code pc231 h.live
  let z234 := op231 z231
  have pc234 : z234.rip = base+234 := by
    change z231.rip+3 = _
    rw [pc231,BitVec.add_assoc];rfl
  have p234 := single234 (s:=z234) code pc234 h.live
  let z237 := op234 z234
  have pc237 : z237.rip = base+237 := by
    change z234.rip+3 = _
    rw [pc234,BitVec.add_assoc];rfl
  have p237 := single237 (s:=z237) code pc237 h.live
  let z240 := op237 z237
  have pc240 : z240.rip = base+240 := by
    change z237.rip+3 = _
    rw [pc237,BitVec.add_assoc];rfl
  have path := p231.trans (p234.trans (p237))
  have flag : Cc.ne.eval z240.flags = true := by
    change Cc.ne.eval (Flags.logic .b ((t.regs.rdi ||| t.regs.rsi) &&& 7) z237.undefBit.1 z237.flags) = _
    rw [flagEq];simp [al]
  have target : z240.rip+2#64+36#64 = base+278 := by rw [pc240,BitVec.add_assoc,BitVec.add_assoc];rfl
  have branch := single240Yes (s:=z240) code pc240 h.live flag (by rw [target];exact e.codeValid 278 (by decide))
  exact ⟨_,path.trans branch,⟨⟨target,h.live,h.df,h.sp,h.bp,h.event,h.size,h.scratch,h.node,h.ready⟩,
    rfl,rfl,rfl,rfl⟩⟩

theorem aligned300 (e : Entry os base s) (h : At base s t 300 before)
    (al : alignedPair t.regs.rdi t.regs.rsi) :
    ∃ u, Path base t (testLog base 300) u ∧ Tested base s t u 311 before := by
  let z300 := t
  have pc300 : z300.rip = base+300 := h.pc
  have code := h.ready.stable.code e
  have p300 := single300 (s:=z300) code pc300 h.live
  let z303 := op300 z300
  have pc303 : z303.rip = base+303 := by
    change z300.rip+3 = _
    rw [pc300,BitVec.add_assoc];rfl
  have p303 := single303 (s:=z303) code pc303 h.live
  let z306 := op303 z303
  have pc306 : z306.rip = base+306 := by
    change z303.rip+3 = _
    rw [pc303,BitVec.add_assoc];rfl
  have p306 := single306 (s:=z306) code pc306 h.live
  let z309 := op306 z306
  have pc309 : z309.rip = base+309 := by
    change z306.rip+3 = _
    rw [pc306,BitVec.add_assoc];rfl
  have path := p300.trans (p303.trans (p306))
  have flag : Cc.ne.eval z309.flags = false := by
    change Cc.ne.eval (Flags.logic .b ((t.regs.rdi ||| t.regs.rsi) &&& 7) z306.undefBit.1 z306.flags) = _
    rw [flagEq];simp [al]
  have target : z309.rip+2#64 = base+311 := by rw [pc309,BitVec.add_assoc];rfl
  have branch := single309No (s:=z309) code pc309 h.live flag
  exact ⟨_,path.trans branch,⟨⟨target,h.live,h.df,h.sp,h.bp,h.event,h.size,h.scratch,h.node,h.ready⟩,
    rfl,rfl,rfl,rfl⟩⟩

theorem unaligned300 (e : Entry os base s) (h : At base s t 300 before)
    (al : ¬alignedPair t.regs.rdi t.regs.rsi) :
    ∃ u, Path base t (testLog base 300) u ∧ Tested base s t u 347 before := by
  let z300 := t
  have pc300 : z300.rip = base+300 := h.pc
  have code := h.ready.stable.code e
  have p300 := single300 (s:=z300) code pc300 h.live
  let z303 := op300 z300
  have pc303 : z303.rip = base+303 := by
    change z300.rip+3 = _
    rw [pc300,BitVec.add_assoc];rfl
  have p303 := single303 (s:=z303) code pc303 h.live
  let z306 := op303 z303
  have pc306 : z306.rip = base+306 := by
    change z303.rip+3 = _
    rw [pc303,BitVec.add_assoc];rfl
  have p306 := single306 (s:=z306) code pc306 h.live
  let z309 := op306 z306
  have pc309 : z309.rip = base+309 := by
    change z306.rip+3 = _
    rw [pc306,BitVec.add_assoc];rfl
  have path := p300.trans (p303.trans (p306))
  have flag : Cc.ne.eval z309.flags = true := by
    change Cc.ne.eval (Flags.logic .b ((t.regs.rdi ||| t.regs.rsi) &&& 7) z306.undefBit.1 z306.flags) = _
    rw [flagEq];simp [al]
  have target : z309.rip+2#64+36#64 = base+347 := by rw [pc309,BitVec.add_assoc,BitVec.add_assoc];rfl
  have branch := single309Yes (s:=z309) code pc309 h.live flag (by rw [target];exact e.codeValid 347 (by decide))
  exact ⟨_,path.trans branch,⟨⟨target,h.live,h.df,h.sp,h.bp,h.event,h.size,h.scratch,h.node,h.ready⟩,
    rfl,rfl,rfl,rfl⟩⟩

end Quic.SendVN.X86_64
