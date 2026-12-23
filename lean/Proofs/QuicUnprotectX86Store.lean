import Proofs.QuicUnprotectX86Setup

namespace Quic.Unprotect.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.Unprotect.Registered
open Quic.HkdfExtract (atByte within Delta inside plus)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}



open Crypto.Baseline (Authority)
variable {auth : Authority}


open Quic.InstallKeys.X86_64 (wordRead)

theorem stablePacket (h : Stable s m) (e : Entry os base s)
    (same : ∀ a, ¬writable (pointers s) a → l.read a = m.read a) : Stable s l := by
  intro a ha
  refine (same a ?_).trans (h a ha)
  rcases ha with f|saved
  · exact f.2
  · have slot : within (bottom s) 1736 a := by
      rw [within,e.low];have := e.stackLower;omega
    rintro (hit|hit)
    · exact e.buffers.packet.apart _ hit slot
    · exact e.buffers.scratch.apart _ hit slot

theorem workPacket (e : Entry os base s)
    (same : ∀ a, ¬writable (pointers s) a → l.read a = m.read a) :
    l.readSize .q (spot s 1632) = m.readSize .q (spot s 1632) := by
  apply read_word_unchanged
  intro i hi
  apply same
  have slot : within (bottom s) 1736 (atByte (spot s 1632) i) := by
    rw [spot,plus];exact e.absolute (by omega)
  rintro (hit|hit)
  · exact e.buffers.packet.apart _ hit slot
  · exact e.buffers.scratch.apart _ hit slot

theorem wordOther (m : Mem) (v : Val) {addr : Val} (room : addr.toNat+8 ≤ 2^64)
    (a : Val) (off : ¬within addr 8 a) :
    (m.writeSize .q addr v).read a = m.read a := by
  apply writeN_outside
  intro i hi eq
  subst a; exact off (inside room hi)

theorem firstWritten (m : Mem) (a : Val) (x : BitVec 8) :
    (m.writeSize .q a (Value.trunc .b (x.setWidth 64))).read a = x := by
  have q := read_written_byte m a (Value.trunc .b (x.setWidth 64)) 8 0 (by decide) (by decide)
  change (m.writeN _ _ 8).read _ = _
  simpa [Value.trunc,Size.mask,truncate_byte,BitVec.setWidth_setWidth_of_le] using q

structure Filling (base : Val) (s t : Cpu) (pc : Nat) (k : Nat) : Prop where
  rip : t.rip = atByte base pc
  live : t.ms = none
  df : t.flags.df = false
  sp : t.regs.rsp = spot s 1624
  buf : t.regs.rbp = s.regs.rsi
  pn : t.regs.r12 = s.regs.rdx
  work : t.mem.readSize .q (spot s 1632) = s.regs.r8
  dst : t.regs.rdi = (pointers s).hp.sample
  count : t.regs.rsi = (pointers s).count
  mask : t.regs.rdx = (pointers s).hp.mask
  stable : Stable s t.mem
  data : Gathering (bottom s) 1736 (pointers s) s.mem.read t.mem.read k

def firstLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+221,3,[(.write,(pointers s).count,8)]⟩,⟨base+224,4,[(.read,s.regs.rsi,1)]⟩,
   ⟨base+228,3,[(.write,(pointers s).hp.sample,8)]⟩]

theorem firstPath (e : Entry os base s) (fit : (pointers s).fits) (h : Pointed base s t) :
    ∃ u, Path base t (firstLog base s) u ∧ Filling base s u 231 0 := by
  let v221 := t
  have c221 := h.pc
  have p221 := single221 (s:=v221) (h.stable.code e) c221 h.live
  let v224 := op221 v221
  have c224 : v224.rip = base+224 := by
    change v221.rip+3 = _
    rw [c221,BitVec.add_assoc];rfl
  have m1 : v224.mem = t.mem.writeSize .q (pointers s).count t.regs.rax := by
    change t.mem.writeSize .q t.regs.rsi _ = _
    rw [h.count]
  have off1 : ∀ a, ¬within (pointers s).count 8 a → v224.mem.read a = t.mem.read a := by
    rw [m1];exact wordOther _ _ e.buffers.count.bound
  have keep1 : ∀ a, ¬writable (pointers s) a → v224.mem.read a = t.mem.read a :=
    fun a off => off1 _ fun hit => off (e.buffers.touch (Nat.le_refl _) (e.buffers.countInside hit))
  have f := stablePacket h.stable e keep1
  have count : Counted (bottom s) 1736 (pointers s) s.mem.read v224.mem.read := by
    apply h.masked.counted e.buffers _ off1
    rw [←wordRead,m1,read_write_word,h.width]
  have p224 := single224 (s:=v224) (f.code e) c224 h.live
  let v228 := op224 v224
  have c228 : v228.rip = base+228 := by
    change v224.rip+4 = _
    rw [c224,BitVec.add_assoc];rfl
  have p228 := single228 (s:=v228) (f.code e) c228 h.live
  let v231 := op228 v228
  have c231 : v231.rip = base+231 := by
    change v228.rip+3 = _
    rw [c228,BitVec.add_assoc];rfl
  have m2 : v231.mem = v224.mem.writeSize .q (pointers s).hp.sample v228.regs.rax := by
    change v224.mem.writeSize .q t.regs.rdi _ = _
    rw [h.dst]
  have off2 : ∀ a, ¬within (pointers s).hp.sample 8 a → v231.mem.read a = v224.mem.read a := by
    rw [m2]
    exact wordOther _ _ (by have := e.buffers.dst.bound;omega)
  have keep2 : ∀ a, ¬writable (pointers s) a → v231.mem.read a = v224.mem.read a :=
    fun a off => off2 _ fun hit => off (e.buffers.touch (by decide) hit)
  change Path _ _ [⟨base+221,3,[(.write,t.regs.rsi,8)]⟩] _ at p221
  change Path _ _ [⟨base+224,4,[(.read,t.regs.rbp,1)]⟩] _ at p224
  change Path _ _ [⟨base+228,3,[(.write,t.regs.rdi,8)]⟩] _ at p228
  rw [h.count] at p221
  rw [h.buf] at p224
  rw [h.dst] at p228
  refine ⟨v231,p221.trans (p224.trans p228),c231,h.live,h.df,h.sp,h.buf,h.pn,
    (workPacket e keep2).trans ((workPacket e keep1).trans h.work),h.dst,h.count,h.mask,
    stablePacket f e keep2,count.beginWindow e.buffers fit ?_ off2⟩
  rw [m2]
  change (v224.mem.writeSize .q _ (Value.trunc .b (v224.mem.readSize .b t.regs.rbp))).read _ = _
  rw [h.buf,readByte]
  exact firstWritten _ _ _

end Quic.Unprotect.X86_64
