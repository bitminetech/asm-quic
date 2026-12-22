import Proofs.QuicInitialDeriveX86Data

namespace Quic.InitialDerive.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InitialDerive.Registered
open Quic.HkdfExtract (atByte within Delta inside plus)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}


theorem cidKept {xs : List UInt8} (size : xs.length ≤ 20) (e : Entry os base s) (d : Delta (bottom s) i n m.read l.read)
    (hi : i < 1936) (sep : i+n ≤ 1616 ∨ 1664 ≤ i)
    (h : Staged (m.readSize .q) m.read (spot s 1616) xs) :
    Staged (l.readSize .q) l.read (spot s 1616) xs := by
  apply h.keep
  · intro j hj
    unfold spot
    rw [plus]
    exact wordKept e d hi (by omega) (by omega)
  · intro j hj
    have bound : j < 20 := Nat.lt_of_lt_of_le hj size
    unfold spot
    rw [plus]
    exact d.kept e.stack hi (by omega) (by omega)

structure ForExtract (os : OS) (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = extractPC (win os) base
  live : t.ms = none
  df : t.flags.df = false
  sp : t.regs.rsp = spot s 1528
  ret : t.mem.readSize .q (spot s 1528) = base+289
  dst : t.regs.rbp = s.regs.rdi
  fixed : Fixed s t.mem
  key : t.regs.rdi = spot s 1568
  msg : t.regs.rsi = spot s 1616
  scratch : t.regs.rdx = spot s 1728
  out : t.regs.rcx = spot s 1664
  size : t.mem.readSize .q (spot s 1728) = 128
  keyBytes : Staged (t.mem.readSize .q) t.mem.read (spot s 1568) salt
  msgBytes : Staged (t.mem.readSize .q) t.mem.read (spot s 1616) (input (pointers base s) (count s) s.mem.read)

def launchLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+246,12,[(.write,spot s 1536+192,8)]⟩,⟨base+258,5,[]⟩,⟨base+263,5,[]⟩,
   ⟨base+268,8,[]⟩,⟨base+276,8,[]⟩,⟨base+284,5,[(.write,spot s 1536-8,8)]⟩]

theorem launch (e : Entry os base s) (can : canonical (extractPC (win os) base) = true)
    (h : At base s t 246)
    (hs : Staged (t.mem.readSize .q) t.mem.read (spot s 1568) salt)
    (hm : Staged (t.mem.readSize .q) t.mem.read (spot s 1616) (input (pointers base s) (count s) s.mem.read)) :
    ∃ u, Path base t (launchLog base s) u ∧ ForExtract os base s u := by
  have len : (input (pointers base s) (count s) s.mem.read).length ≤ 20 := by
    rw [inputSize];exact e.length
  let z246 := t
  have pc246 : z246.rip = base+246 := h.pc
  have p246 := single246 (s:=z246) (h.fixed.code e) pc246 h.live
  rw [show z246.regs.rsp = spot s 1536 from h.sp] at p246
  have addr : t.regs.rsp+192 = spot s 1728 := by rw [h.sp];exact plus _ 1536 192
  let z258 := op246 z246
  have mem : z258.mem = t.mem.writeSize .q (spot s 1728) 128 := by rw [← addr];rfl
  have d : Delta (bottom s) 1728 8 t.mem.read z258.mem.read := by
    rw [mem];exact stored _ _ e _ (by decide)
  have f : Fixed s z258.mem := h.fixed.next e d (by decide)
  have code := f.code e
  have pc258 : z258.rip = base+258 := by
    change z246.rip+12 = _
    rw [pc246,BitVec.add_assoc];rfl
  have p258 := single258 (s:=z258) code pc258 h.live
  let z263 := op258 z258
  have pc263 : z263.rip = base+263 := by
    change z258.rip+5 = _
    rw [pc258,BitVec.add_assoc];rfl
  have p263 := single263 (s:=z263) code pc263 h.live
  let z268 := op263 z263
  have pc268 : z268.rip = base+268 := by
    change z263.rip+5 = _
    rw [pc263,BitVec.add_assoc];rfl
  have p268 := single268 (s:=z268) code pc268 h.live
  let z276 := op268 z268
  have pc276 : z276.rip = base+276 := by
    change z268.rip+8 = _
    rw [pc268,BitVec.add_assoc];rfl
  have p276 := single276 (s:=z276) code pc276 h.live
  let z284 := op276 z276
  have pc284 : z284.rip = base+284 := by
    change z276.rip+8 = _
    rw [pc276,BitVec.add_assoc];rfl
  have p284 := call284 (s:=s) (t:=z284) code pc284 h.live h.sp can
  have push := stored z284.mem s e (base+289) (i:=1528) (by decide)
  refine ⟨_,p246.trans (p258.trans (p263.trans (p268.trans (p276.trans p284)))),
    ⟨rfl,h.live,h.df,rfl,read_write_word _ _ _,h.dst,f.next e push (by decide),?_,?_,addr,?_,?_,?_,?_⟩⟩
  · change t.regs.rsp+32 = _
    rw [h.sp];exact plus _ 1536 32
  · change t.regs.rsp+80 = _
    rw [h.sp];exact plus _ 1536 80
  · change t.regs.rsp+128 = _
    rw [h.sp];exact plus _ 1536 128
  · refine (wordKept e push (k:=1728) (by decide) (by decide) (by decide)).trans ?_
    change z258.mem.readSize .q (spot s 1728) = 128
    rw [mem,read_write_word]
  · exact saltKept e push (by decide) (by decide) (saltKept e d (by decide) (by decide) hs)
  · exact cidKept len e push (by decide) (by decide) (cidKept len e d (by decide) (by decide) hm)

#print axioms launch
end Quic.InitialDerive.X86_64
