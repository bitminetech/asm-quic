import Proofs.QuicUnprotectX86Store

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

def moveFour (m : Mem) (a b : Val) :=
  m.writeSize .d b (Value.trunc .d (Value.trunc .d (m.readSize .d a)))

theorem copiedFour (m : Mem) (a b : Val) (i : Nat) (hi : i < 4) :
    (moveFour m a b).read (atByte b i) = m.read (atByte a i) := by
  change (m.writeN b (Value.trunc .d (Value.trunc .d (m.readN a 4))) 4).read (b + BitVec.ofNat 64 i) = _
  rw [read_written_byte _ _ _ _ _ hi (by decide)]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have low : (0xffffffff#64).getLsbD (8*i+k) = true := by
    have aux : ∀ j : Fin 32, (0xffffffff#64).getLsbD j.val = true := by decide
    exact aux ⟨_,by omega⟩
  simp [Value.trunc,Size.mask,BitVec.getLsbD_ushiftRight,hk,low,readN_bit m a 4 i k hi hk (by omega),atByte]

theorem otherFour (m : Mem) (src dst a : Val)
    (apart : ∀ i < 4, a ≠ atByte dst i) : (moveFour m src dst).read a = m.read a :=
  writeN_outside _ _ _ _ _ apart

def windowLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+231,3,[]⟩,⟨base+234,5,[(.read,(pointers s).window,4)]⟩,
   ⟨base+239,3,[(.write,atByte (pointers s).hp.sample 1,4)]⟩]

theorem windowPath (e : Entry os base s) (fit : (pointers s).fits) (h : Filling base s t 231 0) :
    ∃ u, Path base t (windowLog base s) u ∧ Filling base s u 242 4 := by
  let v231 := t
  have c231 : t.rip = base+231 := h.rip
  have code := h.stable.code e
  have p231 := single231 (s:=v231) code c231 h.live
  let v234 := op231 v231
  have c234 : v234.rip = base+234 := by
    change v231.rip+3 = _
    rw [c231,BitVec.add_assoc];rfl
  have p234 := single234 (s:=v234) code c234 h.live
  let v239 := op234 v234
  have c239 : v239.rip = base+239 := by
    change v234.rip+5 = _
    rw [c234,BitVec.add_assoc];rfl
  have p239 := single239 (s:=v239) code c239 h.live
  let v242 := op239 v239
  have c242 : v242.rip = base+242 := by
    change v239.rip+3 = _
    rw [c239,BitVec.add_assoc];rfl
  let p := pointers s
  have srcAddr : t.regs.rbp+t.regs.r12 = p.window := by rw [h.buf,h.pn];rfl
  have dstAddr : t.regs.rdi+1 = atByte p.hp.sample 1 := by rw [h.dst];rfl
  change Path _ _ [⟨base+234,5,[(.read,t.regs.rbp+t.regs.r12,4)]⟩] _ at p234
  change Path _ _ [⟨base+239,3,[(.write,t.regs.rdi+1,4)]⟩] _ at p239
  rw [srcAddr] at p234
  rw [dstAddr] at p239
  have mem : v242.mem = moveFour t.mem p.window (atByte p.hp.sample 1) := by
    change moveFour t.mem (t.regs.rbp+t.regs.r12) (t.regs.rdi+1) = _
    rw [srcAddr,dstAddr]
  have same : ∀ a, ¬within p.hp.sample 8 a → v242.mem.read a = t.mem.read a := by
    rw [mem]
    intro a off
    apply otherFour
    intro i hi eq
    rw [plus] at eq
    subst a
    exact off (inside (by have : p.hp.sample.toNat+16 ≤ 2^64 := e.buffers.dst.bound;omega) (by omega))
  have keep : ∀ a, ¬writable (pointers s) a → v242.mem.read a = t.mem.read a :=
    fun a off => same _ fun hit => off (e.buffers.touch (by decide) hit)
  refine ⟨v242,p231.trans (p234.trans p239),c242,h.live,h.df,h.sp,h.buf,h.pn,
    (workPacket e keep).trans h.work,h.dst,h.count,h.mask,stablePacket h.stable e keep,
    h.data.toCounted.keep e.buffers same,?_,?_⟩
  · rw [mem]
    refine (otherFour _ _ _ _ ?_).trans h.data.first
    intro i hi
    rw [plus]
    simpa [atByte,p] using e.buffers.laneNe (i:=0) (j:=1+i) (by decide) (by omega) (by omega)
  · intro i hi
    rw [mem,←plus,copiedFour _ _ _ i hi]
    exact h.data.masked.window e.buffers fit hi

#print axioms windowPath
end Quic.Unprotect.X86_64
