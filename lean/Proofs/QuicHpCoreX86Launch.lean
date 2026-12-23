import Proofs.QuicHpCoreX86Jump

namespace Quic.HpCore.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.HpCore.Registered
open Quic.HkdfExtract (atByte within inside plus)

set_option maxRecDepth 24000
set_option maxHeartbeats 8000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}


def launchLog (base : Val) (s : Cpu) :=
  (saveLog base s.regs.rsp 6 ++ [⟨base+10,7,[]⟩]) ++
  [⟨base+17,3,[]⟩,
   ⟨base+20,3,[(.read,s.regs.rsi,8)]⟩,
   ⟨base+23,4,[(.read,s.regs.rsi+8,8)]⟩,
   ⟨base+27,5,[(.write,staging s+112,8)]⟩,
   ⟨base+32,5,[(.write,staging s+120,8)]⟩,
   ⟨base+37,5,[]⟩,
   ⟨base+42,5,[(.write,staging s+48,8)]⟩,
   ⟨base+47,9,[(.write,staging s+32,8)]⟩,
   ⟨base+56,9,[(.write,staging s+40,8)]⟩,
   ⟨base+65,9,[(.write,staging s+56,8)]⟩,
   ⟨base+74,9,[(.write,staging s+64,8)]⟩,
   ⟨base+83,9,[(.write,staging s+72,8)]⟩,
   ⟨base+92,5,[]⟩,
   ⟨base+97,5,[]⟩,
   ⟨base+102,5,[]⟩,
   ⟨base+107,5,[(.write,staging s-8,8)]⟩]

def pack (sp : Val) (m : Mem) (src : Val) :=
  let a := m.writeSize .q (sp+112) (m.readSize .q src)
  let b := a.writeSize .q (sp+120) (m.readSize .q (src+8))
  let c := b.writeSize .q (sp+48) 16
  let d := c.writeSize .q (sp+32) 40
  let f := d.writeSize .q (sp+40) 24
  let g := f.writeSize .q (sp+56) 0
  let h := g.writeSize .q (sp+64) 0
  h.writeSize .q (sp+72) 40

def stagedMemory (s : Cpu) (base : Val) :=
  (pack (staging s) (spills s 6) s.regs.rsi).writeSize .q (spot s 1424) (base+112)

structure Issued (os : OS) (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = childPC os base
  live : t.ms = none
  df : t.flags.df = false
  sp : t.regs.rsp = spot s 1424
  key : t.regs.rdi = s.regs.rdi
  sample : t.regs.rsi = staging s+112
  input : t.regs.rdx = staging s+32
  output : t.regs.rcx = staging s+72
  mask : t.regs.rbp = s.regs.rdx
  ret : t.mem.readSize .q t.regs.rsp = base+112
  fixed : Fixed s t.mem
  memory : t.mem = stagedMemory s base

theorem launch (e : Entry os base s) (can : canonical (childPC os base) = true) :
    ∃ t, Path base s (launchLog base s) t ∧ Issued os base s t := by
  let z17 := adjust s
  have c17 : z17.rip = base+17 := by
    change s.rip+10+7 = _
    rw [e.pc,BitVec.add_assoc];rfl
  have sp : z17.regs.rsp = staging s := by
    change s.regs.rsp-48-136 = _
    unfold staging;bv_omega
  have f17 : Fixed s z17.mem := initial e
  have p17 := single17 (s:=z17) (f17.code e) c17 e.running
  let z20 := op17 z17
  have c20 : z20.rip = base+20 := by
    change z17.rip+3 = _
    rw [c17,BitVec.add_assoc];rfl
  have p20 := single20 (s:=z20) (f17.code e) c20 e.running
  let z23 := op20 z20
  have c23 : z23.rip = base+23 := by
    change z20.rip+3 = _
    rw [c20,BitVec.add_assoc];rfl
  have p23 := single23 (s:=z23) (f17.code e) c23 e.running
  let z27 := op23 z23
  have c27 : z27.rip = base+27 := by
    change z23.rip+4 = _
    rw [c23,BitVec.add_assoc];rfl
  have p27 := single27 (s:=z27) (f17.code e) c27 e.running
  change Path base z27 [⟨base+27,5,[(.write,z17.regs.rsp+112,8)]⟩] _ at p27
  rw [sp] at p27
  let z32 := op27 z27
  have c32 : z32.rip = base+32 := by
    change z27.rip+5 = _
    rw [c27,BitVec.add_assoc];rfl
  have f32 : Fixed s z32.mem := by
    change Fixed s (z27.mem.writeSize .q (z17.regs.rsp+112) z27.regs.rax)
    rw [sp]
    exact f17.store e _ 112 (by decide)
  have p32 := single32 (s:=z32) (f32.code e) c32 e.running
  change Path base z32 [⟨base+32,5,[(.write,z17.regs.rsp+120,8)]⟩] _ at p32
  rw [sp] at p32
  let z37 := op32 z32
  have c37 : z37.rip = base+37 := by
    change z32.rip+5 = _
    rw [c32,BitVec.add_assoc];rfl
  have f37 : Fixed s z37.mem := by
    change Fixed s (z32.mem.writeSize .q (z17.regs.rsp+120) z32.regs.rcx)
    rw [sp]
    exact f32.store e _ 120 (by decide)
  have p37 := single37 (s:=z37) (f37.code e) c37 e.running
  let z42 := op37 z37
  have c42 : z42.rip = base+42 := by
    change z37.rip+5 = _
    rw [c37,BitVec.add_assoc];rfl
  have p42 := single42 (s:=z42) (f37.code e) c42 e.running
  change Path base z42 [⟨base+42,5,[(.write,z17.regs.rsp+48,8)]⟩] _ at p42
  rw [sp] at p42
  let z47 := op42 z42
  have c47 : z47.rip = base+47 := by
    change z42.rip+5 = _
    rw [c42,BitVec.add_assoc];rfl
  have f47 : Fixed s z47.mem := by
    change Fixed s (z42.mem.writeSize .q (z17.regs.rsp+48) z42.regs.rax)
    rw [sp]
    exact f37.store e _ 48 (by decide)
  have p47 := single47 (s:=z47) (f47.code e) c47 e.running
  change Path base z47 [⟨base+47,9,[(.write,z17.regs.rsp+32,8)]⟩] _ at p47
  rw [sp] at p47
  let z56 := op47 z47
  have c56 : z56.rip = base+56 := by
    change z47.rip+9 = _
    rw [c47,BitVec.add_assoc];rfl
  have f56 : Fixed s z56.mem := by
    change Fixed s (z47.mem.writeSize .q (z17.regs.rsp+32) 40)
    rw [sp]
    exact f47.store e _ 32 (by decide)
  have p56 := single56 (s:=z56) (f56.code e) c56 e.running
  change Path base z56 [⟨base+56,9,[(.write,z17.regs.rsp+40,8)]⟩] _ at p56
  rw [sp] at p56
  let z65 := op56 z56
  have c65 : z65.rip = base+65 := by
    change z56.rip+9 = _
    rw [c56,BitVec.add_assoc];rfl
  have f65 : Fixed s z65.mem := by
    change Fixed s (z56.mem.writeSize .q (z17.regs.rsp+40) 24)
    rw [sp]
    exact f56.store e _ 40 (by decide)
  have p65 := single65 (s:=z65) (f65.code e) c65 e.running
  change Path base z65 [⟨base+65,9,[(.write,z17.regs.rsp+56,8)]⟩] _ at p65
  rw [sp] at p65
  let z74 := op65 z65
  have c74 : z74.rip = base+74 := by
    change z65.rip+9 = _
    rw [c65,BitVec.add_assoc];rfl
  have f74 : Fixed s z74.mem := by
    change Fixed s (z65.mem.writeSize .q (z17.regs.rsp+56) 0)
    rw [sp]
    exact f65.store e _ 56 (by decide)
  have p74 := single74 (s:=z74) (f74.code e) c74 e.running
  change Path base z74 [⟨base+74,9,[(.write,z17.regs.rsp+64,8)]⟩] _ at p74
  rw [sp] at p74
  let z83 := op74 z74
  have c83 : z83.rip = base+83 := by
    change z74.rip+9 = _
    rw [c74,BitVec.add_assoc];rfl
  have f83 : Fixed s z83.mem := by
    change Fixed s (z74.mem.writeSize .q (z17.regs.rsp+64) 0)
    rw [sp]
    exact f74.store e _ 64 (by decide)
  have p83 := single83 (s:=z83) (f83.code e) c83 e.running
  change Path base z83 [⟨base+83,9,[(.write,z17.regs.rsp+72,8)]⟩] _ at p83
  rw [sp] at p83
  let z92 := op83 z83
  have c92 : z92.rip = base+92 := by
    change z83.rip+9 = _
    rw [c83,BitVec.add_assoc];rfl
  have f92 : Fixed s z92.mem := by
    change Fixed s (z83.mem.writeSize .q (z17.regs.rsp+72) 40)
    rw [sp]
    exact f83.store e _ 72 (by decide)
  have p92 := single92 (s:=z92) (f92.code e) c92 e.running
  let z97 := op92 z92
  have c97 : z97.rip = base+97 := by
    change z92.rip+5 = _
    rw [c92,BitVec.add_assoc];rfl
  have p97 := single97 (s:=z97) (f92.code e) c97 e.running
  let z102 := op97 z97
  have c102 : z102.rip = base+102 := by
    change z97.rip+5 = _
    rw [c97,BitVec.add_assoc];rfl
  have p102 := single102 (s:=z102) (f92.code e) c102 e.running
  let z107 := op102 z102
  have c107 : z107.rip = base+107 := by
    change z102.rip+5 = _
    rw [c102,BitVec.add_assoc];rfl
  have p107 := call107 (t:=z107) (os:=os) (f92.code e) c107 e.running sp can
  refine ⟨_,(prefixPath e).trans (p17.trans (p20.trans (p23.trans (p27.trans (p32.trans (p37.trans (p42.trans (p47.trans (p56.trans (p65.trans (p74.trans (p83.trans (p92.trans (p97.trans (p102.trans (p107)))))))))))))))),
    rfl,e.running,e.forward,rfl,rfl,?_,?_,?_,rfl,read_write_word _ _ _,f92.link e _,?_⟩
  · exact congrArg (· + 112) sp
  · exact congrArg (· + 32) sp
  · exact congrArg (· + 72) sp
  · change (pack z17.regs.rsp (spills s 6) s.regs.rsi).writeSize .q (spot s 1424) (base+112) = _
    rw [sp];rfl

#print axioms launch

end Quic.HpCore.X86_64
