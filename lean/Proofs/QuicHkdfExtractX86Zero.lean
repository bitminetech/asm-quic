import Proofs.QuicHkdfExtractX86Init
import Proofs.QuicHkdfExtractX86Jump

namespace Quic.HkdfExtract.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.HkdfExtract.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

def Cleared (s : Cpu) (m : Mem) (k : Nat) :=
  ∀ i < 32, m.read (atByte (spot s k) i) = 0

theorem Cleared.keep (e : Entry os base s) (h : Cleared s m k)
    (d : Delta (bottom s) i n m.read l.read) (lo : i < 1232) (hi : k+32 ≤ 1232)
    (sep : i+n ≤ k ∨ k+32 ≤ i) : Cleared s l k :=
  fun q hq => (d.payload e.area.stack lo hi sep q hq).trans (h q hq)

def clearLog77 (base : Val) (s : Cpu) : List Event :=
  [⟨base+77,5,[]⟩,
   ⟨base+82,5,[]⟩,
   ⟨base+87,8,[(.write,spot s 848+304,8)]⟩,
   ⟨base+95,8,[]⟩,
   ⟨base+103,5,[(.write,spot s 848-8,8)]⟩]

theorem clear77 (e : Entry os base s) (h : At base s t 77) (hd : Headers s t.mem) :
    ∃ v u, Path base t (clearLog77 base s) v ∧
      Quic.Zero.X86_64.Executes (zeroPC base) (zeroLog base s 904) v u ∧
      At base s u 108 ∧ Headers s u.mem ∧ Cleared s u.mem 904 := by
  let z77 := t
  have pc77 : z77.rip = base+77 := h.pc
  have sp := h.sp
  have f77 : Fixed s z77.mem := h.fixed
  have p77 := single77 (s:=z77) (f77.code e) pc77 h.live
  let z82 := op77 z77
  have pc82 : z82.rip = base+82 := by
    change z77.rip+5 = _
    rw [pc77,BitVec.add_assoc];rfl
  have p82 := single82 (s:=z82) (f77.code e) pc82 h.live
  let z87 := op82 z82
  have pc87 : z87.rip = base+87 := by
    change z82.rip+5 = _
    rw [pc82,BitVec.add_assoc];rfl
  have p87 := single87 (s:=z87) (f77.code e) pc87 h.live
  have sp87 : z87.regs.rsp = spot s 848 := sp
  rw [sp87] at p87
  let z95 := op87 z87
  have pc95 : z95.rip = base+95 := by
    change z87.rip+8 = _
    rw [pc87,BitVec.add_assoc];rfl
  have a87 : z87.regs.rsp+304 = spot s 1152 := by
    rw [sp87];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have mem95 : z95.mem = z77.mem.writeSize .q (spot s 1152) (32) := by
    rw [← a87];rfl
  have d95 : Delta (bottom s) 1152 8 z77.mem.read z95.mem.read := by
    rw [mem95];exact stored _ _ e _ (by decide)
  have f95 : Fixed s z95.mem := f77.next e d95 (by decide)
  have p95 := single95 (s:=z95) (f95.code e) pc95 h.live
  let z103 := op95 z95
  have pc103 : z103.rip = base+103 := by
    change z95.rip+8 = _
    rw [pc95,BitVec.add_assoc];rfl
  let v := invoke s z103 (zeroPC base) (base+108)
  have jump := call103 (t:=z103) e f95 pc103 h.live h.sp
  have slot : v.mem = z95.mem.writeSize .q (spot s 840) (base+108) := rfl
  have ds : Delta (bottom s) 840 8 z95.mem.read v.mem.read := by
    rw [slot];exact stored _ _ e _ (by decide)
  have leaf : Leaf base s v 904 108 := by
    refine ⟨h.live,h.df,rfl,h.salt,h.ikm,h.dst,f95.next e ds (by decide),?_,?_,
      read_write_word _ _ _,by decide,by decide,by decide,by decide⟩
    · change t.regs.rsp + 56 = _
      rw [sp];unfold spot atByte;rw [BitVec.add_assoc];rfl
    · rw [wordKept e ds (by decide) (by decide) (by decide),mem95,read_write_word]
  have arg : v.regs.rsi = spot s 1152 := by
    change t.regs.rsp+304 = _
    rw [sp];unfold spot atByte;rw [BitVec.add_assoc];rfl
  obtain ⟨u,run,live,delta,clear⟩ := zeroLeaf e leaf rfl arg
  have h1 := hd.keep e d95 (by decide) (by decide) (by decide)
  have h2 := h1.keep e ds (by decide) (by decide) (by decide)
  have h3 := h2.keep e delta (by decide) (by decide) (by decide)
  exact ⟨v,u,(p77.trans (p82.trans (p87.trans (p95)))).trans jump,run,live,h3,clear⟩

def clearLog108 (base : Val) (s : Cpu) : List Event :=
  [⟨base+108,5,[]⟩,
   ⟨base+113,5,[]⟩,
   ⟨base+118,8,[(.write,spot s 848+304,8)]⟩,
   ⟨base+126,8,[]⟩,
   ⟨base+134,5,[(.write,spot s 848-8,8)]⟩]

theorem clear108 (e : Entry os base s) (h : At base s t 108) (hd : Headers s t.mem)
    (salt : Cleared s t.mem 904) :
    ∃ v u, Path base t (clearLog108 base s) v ∧
      Quic.Zero.X86_64.Executes (zeroPC base) (zeroLog base s 960) v u ∧
      At base s u 139 ∧ Headers s u.mem ∧ Cleared s u.mem 904 ∧ Cleared s u.mem 960 := by
  let z108 := t
  have pc108 : z108.rip = base+108 := h.pc
  have sp := h.sp
  have f108 : Fixed s z108.mem := h.fixed
  have p108 := single108 (s:=z108) (f108.code e) pc108 h.live
  let z113 := op108 z108
  have pc113 : z113.rip = base+113 := by
    change z108.rip+5 = _
    rw [pc108,BitVec.add_assoc];rfl
  have p113 := single113 (s:=z113) (f108.code e) pc113 h.live
  let z118 := op113 z113
  have pc118 : z118.rip = base+118 := by
    change z113.rip+5 = _
    rw [pc113,BitVec.add_assoc];rfl
  have p118 := single118 (s:=z118) (f108.code e) pc118 h.live
  have sp118 : z118.regs.rsp = spot s 848 := sp
  rw [sp118] at p118
  let z126 := op118 z118
  have pc126 : z126.rip = base+126 := by
    change z118.rip+8 = _
    rw [pc118,BitVec.add_assoc];rfl
  have a118 : z118.regs.rsp+304 = spot s 1152 := by
    rw [sp118];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have mem126 : z126.mem = z108.mem.writeSize .q (spot s 1152) (32) := by
    rw [← a118];rfl
  have d126 : Delta (bottom s) 1152 8 z108.mem.read z126.mem.read := by
    rw [mem126];exact stored _ _ e _ (by decide)
  have f126 : Fixed s z126.mem := f108.next e d126 (by decide)
  have p126 := single126 (s:=z126) (f126.code e) pc126 h.live
  let z134 := op126 z126
  have pc134 : z134.rip = base+134 := by
    change z126.rip+8 = _
    rw [pc126,BitVec.add_assoc];rfl
  let v := invoke s z134 (zeroPC base) (base+139)
  have jump := call134 (t:=z134) e f126 pc134 h.live h.sp
  have slot : v.mem = z126.mem.writeSize .q (spot s 840) (base+139) := rfl
  have ds : Delta (bottom s) 840 8 z126.mem.read v.mem.read := by
    rw [slot];exact stored _ _ e _ (by decide)
  have leaf : Leaf base s v 960 139 := by
    refine ⟨h.live,h.df,rfl,h.salt,h.ikm,h.dst,f126.next e ds (by decide),?_,?_,
      read_write_word _ _ _,by decide,by decide,by decide,by decide⟩
    · change t.regs.rsp + 112 = _
      rw [sp];unfold spot atByte;rw [BitVec.add_assoc];rfl
    · rw [wordKept e ds (by decide) (by decide) (by decide),mem126,read_write_word]
  have arg : v.regs.rsi = spot s 1152 := by
    change t.regs.rsp+304 = _
    rw [sp];unfold spot atByte;rw [BitVec.add_assoc];rfl
  obtain ⟨u,run,live,delta,clear⟩ := zeroLeaf e leaf rfl arg
  have h1 := hd.keep e d126 (by decide) (by decide) (by decide)
  have h2 := h1.keep e ds (by decide) (by decide) (by decide)
  have h3 := h2.keep e delta (by decide) (by decide) (by decide)
  have c1 := salt.keep e d126 (by decide) (by decide) (by decide)
  have c2 := c1.keep e ds (by decide) (by decide) (by decide)
  have c3 := c2.keep e delta (by decide) (by decide) (by decide)
  exact ⟨v,u,(p108.trans (p113.trans (p118.trans (p126)))).trans jump,run,live,h3,c3,clear⟩

#print axioms clear108
end Quic.HkdfExtract.X86_64
