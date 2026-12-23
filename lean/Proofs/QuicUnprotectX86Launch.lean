import Proofs.QuicUnprotectX86Sample
import Expected.QuicUnprotectX86Grants
import Proofs.QuicHpCoreX86Equal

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

structure ReadyHp (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = childPC base
  live : t.ms = none
  df : t.flags.df = false
  sp : t.regs.rsp = spot s 1616
  ret : t.mem.readSize .q (spot s 1616) = base+163
  key : t.regs.rdi = (pointers s).hp.key
  sample : t.regs.rsi = (pointers s).hp.sample
  mask : t.regs.rdx = (pointers s).hp.mask
  buf : t.regs.rbp = s.regs.rsi
  pn : t.regs.r12 = s.regs.rdx
  work : t.mem.readSize .q (spot s 1632) = s.regs.r8
  stable : Stable s t.mem
  copied : Copied (bottom s) 1736 (pointers s) s.mem.read t.mem.read

def launchLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+135,4,[]⟩,⟨base+139,5,[(.read,spot s 1632,8)]⟩,⟨base+144,7,[]⟩,⟨base+151,7,[]⟩,
   ⟨base+158,5,[(.write,spot s 1624-8,8)]⟩]

theorem Stable.push (h : Stable s m) (e : Entry os base s)
    (d : Delta (bottom s) 1616 8 m.read l.read) : Stable s l := by
  intro a ha
  refine (d _ ?_).trans (h a ha)
  rw [within,index e.bound (show 1616 < 1736 by decide),e.low]
  have := e.stackLower
  rcases ha with free|save
  · have := free.1;unfold stackFree outside at this;omega
  · omega

theorem pushOff (e : Entry os base s) (d : Delta (bottom s) 1616 8 m.read l.read)
    (off : ¬within (bottom s) 1736 a) : l.read a = m.read a :=
  d _ fun hit => off (subrange e.bound (i:=1616) (j:=8) (by decide) hit)

theorem launch (e : Entry os base s) (g : Grants os base s auth) (h : Retained s t)
    (pc : t.rip = base+135) :
    ∃ u, Path base t (launchLog base s) u ∧ ReadyHp base s u := by
  let v135 := t
  have c135 := pc
  have code := h.stable.code e
  have p135 := single135 (s:=v135) code c135 h.live
  let v139 := op135 v135
  have c139 : v139.rip = base+139 := by
    change v135.rip+4 = _
    rw [c135,BitVec.add_assoc];rfl
  have p139 := single139 (s:=v139) code c139 h.live
  let v144 := op139 v139
  have c144 : v144.rip = base+144 := by
    change v139.rip+5 = _
    rw [c139,BitVec.add_assoc];rfl
  have p144 := single144 (s:=v144) code c144 h.live
  let v151 := op144 v144
  have c151 : v151.rip = base+151 := by
    change v144.rip+7 = _
    rw [c144,BitVec.add_assoc];rfl
  have p151 := single151 (s:=v151) code c151 h.live
  let v158 := op151 v151
  have c158 : v158.rip = base+158 := by
    change v151.rip+7 = _
    rw [c151,BitVec.add_assoc];rfl
  have can : canonical (childPC base) = true := by
    simpa [atByte] using g.childValid 0 (by decide)
  have p158 := call158 (t:=v158) code c158 h.live h.sp can
  have a : t.regs.rsp+8 = spot s 1632 := by rw [h.sp];exact plus _ 1624 8
  change Path _ _ [⟨base+139,5,[(.read,t.regs.rsp+8,8)]⟩] _ at p139
  rw [a] at p139
  let u := invoke s v158 (childPC base) (base+163)
  have d : Delta (bottom s) 1616 8 t.mem.read u.mem.read :=
    stored t.mem s e (base+163) (by decide)
  refine ⟨u,p135.trans (p139.trans (p144.trans (p151.trans p158))),rfl,h.live,h.df,rfl,
    read_write_word _ _ _,?_,?_,?_,h.buf,h.pn,?_,h.stable.push e d,?_,?_⟩
  · change t.regs.rbx+32 = _
    rw [h.key];rfl
  · change t.mem.readSize .q (t.regs.rsp+8)+3368 = _
    rw [a,h.work];rfl
  · change t.mem.readSize .q (t.regs.rsp+8)+3384 = _
    rw [a,h.work];rfl
  · rw [wordKept e d (by decide) (by decide) (by decide),h.work]
  · intro i hi
    exact (pushOff e d (e.buffers.dst.away hi)).trans (h.copied.bytes i hi)
  · intro x off free
    exact (pushOff e d off).trans (h.copied.frame x off free)

end Quic.Unprotect.X86_64
