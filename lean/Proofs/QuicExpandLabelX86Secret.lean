import Proofs.QuicExpandLabelX86Init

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

structure Contents (s : Cpu) (m : Mem) : Prop where
  fields : Meta s m
  ptr : m.readSize .q (spot s 888) = spot s 976
  secret : Secret s m

theorem Contents.keep (h : Contents s m) (e : Entry os base s)
    (d : Same s m l 864 88) : Contents s l := by
  refine ⟨h.fields.keep e ?_,(d.word e (by decide) (by decide) (by decide)).trans h.ptr,
    h.secret.keep e ?_⟩
  · intro p hit
    apply d
    unfold within at *
    omega
  · intro p hit
    apply d
    rw [within,e.area.stack.index (by decide)]
    rw [within,e.area.stack.index (by decide)] at hit
    omega

structure KeyReady (base : Val) (s t : Cpu) : Prop where
  atSite : At base s t 116
  label : t.regs.rbp = s.regs.rsi
  size : t.regs.r12 = s.regs.rdx
  context : t.regs.r13 = s.regs.rcx
  ptr : t.regs.rax = spot s 976
  contents : Contents s t.mem

def secretLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+71,3,[(.read,s.regs.rdi,8)]⟩,
   ⟨base+74,4,[(.read,s.regs.rdi+8,8)]⟩,
   ⟨base+78,5,[(.write,spot s 864+56,8)]⟩,
   ⟨base+83,5,[(.write,spot s 864+64,8)]⟩,
   ⟨base+88,4,[(.read,s.regs.rdi+16,8)]⟩,
   ⟨base+92,4,[(.read,s.regs.rdi+24,8)]⟩,
   ⟨base+96,5,[(.write,spot s 864+72,8)]⟩,
   ⟨base+101,5,[(.write,spot s 864+80,8)]⟩,
   ⟨base+106,5,[]⟩,
   ⟨base+111,5,[(.write,spot s 864+24,8)]⟩]

theorem stageSecret (e : Entry os base s) (h : Start base s t) :
    ∃ u, Path base t (secretLog base s) u ∧ KeyReady base s u := by
  let z71 := t
  have pc71 : z71.rip = base+71 := h.atSite.pc
  have sp := h.atSite.sp
  have f71 := h.atSite.fixed
  have p71 := single71 (s:=z71) (f71.code e) pc71 h.atSite.live
  have sp71 : z71.regs.rbx = s.regs.rdi := h.key
  rw [sp71] at p71
  let z74 := op71 z71
  have pc74 : z74.rip = base+74 := by
    change z71.rip+3 = _
    rw [pc71,BitVec.add_assoc];rfl
  have p74 := single74 (s:=z74) (f71.code e) pc74 h.atSite.live
  have sp74 : z74.regs.rbx = s.regs.rdi := h.key
  rw [sp74] at p74
  let z78 := op74 z74
  have pc78 : z78.rip = base+78 := by
    change z74.rip+4 = _
    rw [pc74,BitVec.add_assoc];rfl
  have p78 := single78 (s:=z78) (f71.code e) pc78 h.atSite.live
  have sp78 : z78.regs.rsp = spot s 864 := sp
  rw [sp78] at p78
  let z83 := op78 z78
  have pc83 : z83.rip = base+83 := by
    change z78.rip+5 = _
    rw [pc78,BitVec.add_assoc];rfl
  have a78 : z78.regs.rsp+56 = spot s 920 := by
    rw [sp78];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have mem83 : z83.mem = z71.mem.writeSize .q (spot s 920) (z78.regs.rax) := by
    rw [← a78];rfl
  have d83 : Delta (bottom s) 920 8 z71.mem.read z83.mem.read := by
    rw [mem83];exact stored _ _ e _ (by decide)
  have f83 : Fixed s z83.mem := f71.next e d83 (by decide)
  have p83 := single83 (s:=z83) (f83.code e) pc83 h.atSite.live
  have sp83 : z83.regs.rsp = spot s 864 := sp
  rw [sp83] at p83
  let z88 := op83 z83
  have pc88 : z88.rip = base+88 := by
    change z83.rip+5 = _
    rw [pc83,BitVec.add_assoc];rfl
  have a83 : z83.regs.rsp+64 = spot s 928 := by
    rw [sp83];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have mem88 : z88.mem = z83.mem.writeSize .q (spot s 928) (z83.regs.rcx) := by
    rw [← a83];rfl
  have d88 : Delta (bottom s) 928 8 z83.mem.read z88.mem.read := by
    rw [mem88];exact stored _ _ e _ (by decide)
  have f88 : Fixed s z88.mem := f83.next e d88 (by decide)
  have p88 := single88 (s:=z88) (f88.code e) pc88 h.atSite.live
  have sp88 : z88.regs.rbx = s.regs.rdi := h.key
  rw [sp88] at p88
  let z92 := op88 z88
  have pc92 : z92.rip = base+92 := by
    change z88.rip+4 = _
    rw [pc88,BitVec.add_assoc];rfl
  have p92 := single92 (s:=z92) (f88.code e) pc92 h.atSite.live
  have sp92 : z92.regs.rbx = s.regs.rdi := h.key
  rw [sp92] at p92
  let z96 := op92 z92
  have pc96 : z96.rip = base+96 := by
    change z92.rip+4 = _
    rw [pc92,BitVec.add_assoc];rfl
  have p96 := single96 (s:=z96) (f88.code e) pc96 h.atSite.live
  have sp96 : z96.regs.rsp = spot s 864 := sp
  rw [sp96] at p96
  let z101 := op96 z96
  have pc101 : z101.rip = base+101 := by
    change z96.rip+5 = _
    rw [pc96,BitVec.add_assoc];rfl
  have a96 : z96.regs.rsp+72 = spot s 936 := by
    rw [sp96];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have mem101 : z101.mem = z88.mem.writeSize .q (spot s 936) (z96.regs.rax) := by
    rw [← a96];rfl
  have d101 : Delta (bottom s) 936 8 z88.mem.read z101.mem.read := by
    rw [mem101];exact stored _ _ e _ (by decide)
  have f101 : Fixed s z101.mem := f88.next e d101 (by decide)
  have p101 := single101 (s:=z101) (f101.code e) pc101 h.atSite.live
  have sp101 : z101.regs.rsp = spot s 864 := sp
  rw [sp101] at p101
  let z106 := op101 z101
  have pc106 : z106.rip = base+106 := by
    change z101.rip+5 = _
    rw [pc101,BitVec.add_assoc];rfl
  have a101 : z101.regs.rsp+80 = spot s 944 := by
    rw [sp101];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have mem106 : z106.mem = z101.mem.writeSize .q (spot s 944) (z101.regs.rcx) := by
    rw [← a101];rfl
  have d106 : Delta (bottom s) 944 8 z101.mem.read z106.mem.read := by
    rw [mem106];exact stored _ _ e _ (by decide)
  have f106 : Fixed s z106.mem := f101.next e d106 (by decide)
  have p106 := single106 (s:=z106) (f106.code e) pc106 h.atSite.live
  let z111 := op106 z106
  have pc111 : z111.rip = base+111 := by
    change z106.rip+5 = _
    rw [pc106,BitVec.add_assoc];rfl
  have p111 := single111 (s:=z111) (f106.code e) pc111 h.atSite.live
  have sp111 : z111.regs.rsp = spot s 864 := sp
  rw [sp111] at p111
  let z116 := op111 z111
  have pc116 : z116.rip = base+116 := by
    change z111.rip+5 = _
    rw [pc111,BitVec.add_assoc];rfl
  have a111 : z111.regs.rsp+24 = spot s 888 := by
    rw [sp111];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have mem116 : z116.mem = z106.mem.writeSize .q (spot s 888) (z111.regs.rax) := by
    rw [← a111];rfl
  have d116 : Delta (bottom s) 888 8 z106.mem.read z116.mem.read := by
    rw [mem116];exact stored _ _ e _ (by decide)
  have f116 : Fixed s z116.mem := f106.next e d116 (by decide)
  have ptr : z111.regs.rax = spot s 976 := by
    change t.regs.rsp+112 = _
    rw [sp];exact plus _ _ 112
  have keep : Same s t.mem z116.mem 864 24 :=
    (((((sameDelta (s:=s) e d83 (by decide) (by decide) (by decide)).trans
      (sameDelta (s:=s) e d88 (by decide) (by decide) (by decide))).trans
      (sameDelta (s:=s) e d101 (by decide) (by decide) (by decide))).trans
      (sameDelta (s:=s) e d106 (by decide) (by decide) (by decide))).trans
      (sameDelta (s:=s) e d116 (by decide) (by decide) (by decide)))
  have hd : Same s t.mem z116.mem 896 24 :=
    (((((sameDelta (s:=s) e d83 (by decide) (by decide) (by decide)).trans
      (sameDelta (s:=s) e d88 (by decide) (by decide) (by decide))).trans
      (sameDelta (s:=s) e d101 (by decide) (by decide) (by decide))).trans
      (sameDelta (s:=s) e d106 (by decide) (by decide) (by decide))).trans
      (sameDelta (s:=s) e d116 (by decide) (by decide) (by decide)))
  refine ⟨_,p71.trans (p74.trans (p78.trans (p83.trans (p88.trans (p92.trans (p96.trans (p101.trans (p106.trans (p111))))))))),⟨pc116,h.atSite.live,h.atSite.df,sp,f116⟩,h.label,h.size,h.context,ptr,
    h.fields.keep e keep,?_,h.header.keep ?_,secretWords _ _ ?_ ?_ ?_ ?_⟩
  · rw [mem116,read_write_word,ptr]
  · intro j hj
    rw [plus]
    exact hd.word e (by omega) (by omega) (by decide)
  · rw [wordKept e d116 (by decide) (by decide) (by decide),
        wordKept e d106 (by decide) (by decide) (by decide),
        wordKept e d101 (by decide) (by decide) (by decide),
        wordKept e d88 (by decide) (by decide) (by decide),
        mem83,
        read_write_word]
    change z71.mem.readSize .q (t.regs.rbx) = _
    rw [h.key]
    rw [show atByte s.regs.rdi 0 = s.regs.rdi by simp [atByte]]
    simpa [atByte] using f71.secretWord (i:=0) e (by decide)
  · rw [wordKept e d116 (by decide) (by decide) (by decide),
        wordKept e d106 (by decide) (by decide) (by decide),
        wordKept e d101 (by decide) (by decide) (by decide),
        mem88,
        read_write_word]
    change z71.mem.readSize .q (t.regs.rbx+8) = _
    rw [h.key]
    exact f71.secretWord (i:=8) e (by decide)
  · rw [wordKept e d116 (by decide) (by decide) (by decide),
        wordKept e d106 (by decide) (by decide) (by decide),
        mem101,
        read_write_word]
    change z88.mem.readSize .q (t.regs.rbx+16) = _
    rw [h.key]
    exact f88.secretWord (i:=16) e (by decide)
  · rw [wordKept e d116 (by decide) (by decide) (by decide),
        mem106,
        read_write_word]
    change z88.mem.readSize .q (t.regs.rbx+24) = _
    rw [h.key]
    exact f88.secretWord (i:=24) e (by decide)

end Quic.ExpandLabel.X86_64
