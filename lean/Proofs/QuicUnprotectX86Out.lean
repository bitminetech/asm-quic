import Proofs.QuicUnprotectX86Send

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

def firstOut (base : Val) (s : Cpu) : List Event :=
  [⟨base+267,8,[(.read,(pointers s).hp.sample,1)]⟩,
   ⟨base+275,3,[(.write,s.regs.rsi,1)]⟩,⟨base+278,5,[]⟩]

theorem sendFirst (e : Entry os base s) (fit : (pointers s).fits) (h : Sending base s t) :
    ∃ u, Path base t (firstOut base s) u ∧ Back base s u ∧ u.regs.rax = 0 ∧
      u.flags.df = false ∧ Post (bottom s) 1736 (pointers s) s.mem.read u.mem.read 0 := by
  let v267 := t
  have c267 := h.pc
  have code := h.stable.code e
  have p267 := single267 (s:=v267) code c267 h.live
  let v275 := op267 v267
  have c275 : v275.rip = base+275 := by
    change v267.rip+8 = _
    rw [c267,BitVec.add_assoc];rfl
  have p275 := single275 (s:=v275) code c275 h.live
  let v278 := op275 v275
  have c278 : v278.rip = base+278 := by
    change v275.rip+3 = _
    rw [c275,BitVec.add_assoc];rfl
  have srcAddr : t.regs.r11+3368 = (pointers s).hp.sample := by rw [h.work];rfl
  change Path _ _ [⟨base+275,3,[(.write,t.regs.rbp,1)]⟩] _ at p275
  rw [srcAddr] at p267
  rw [h.buf] at p275
  let v := Value.trunc .b (Value.trunc .b (t.mem.readSize .b (pointers s).hp.sample))
  have mem : v278.mem = t.mem.writeSize .b s.regs.rsi v := by
    change t.mem.writeSize .b t.regs.rbp (Value.trunc .b (Value.trunc .b (t.mem.readSize .b (t.regs.r11+3368)))) = _
    rw [srcAddr,h.buf]
  have same : ∀ a, a ≠ s.regs.rsi → v278.mem.read a = t.mem.read a := by
    rw [mem];intro a ne
    apply writeN_outside
    intro i hi
    change i < 1 at hi
    have eq : i = 0 := by omega
    subst i;simpa using ne
  have keep : ∀ a, ¬writable (pointers s) a → v278.mem.read a = t.mem.read a := by
    intro a off
    apply same
    rintro rfl
    apply off
    left
    change within s.regs.rsi s.regs.rcx.toNat s.regs.rsi
    change s.regs.rdx.toNat+20 ≤ s.regs.rcx.toNat at fit
    unfold within;omega
  have stable := stablePacket h.stable e keep
  have p278 := single278 (s:=v278) (stable.code e) c278 h.live
  let v283 := op278 v278
  have c283 : v283.rip = base+283 := by
    change v278.rip+5 = _
    rw [c278,BitVec.add_assoc];rfl
  refine ⟨_,p267.trans (p275.trans p278),⟨c283,h.live,?_,stable⟩,rfl,h.df,
    h.data.finish (u:=v278.mem.read) e.buffers fit ?_ same⟩
  · change t.regs.rsp = _
    rw [h.sp];unfold spot bottom atByte;bv_omega
  · change v278.mem.read s.regs.rsi = _
    rw [mem]
    have q := read_written_byte t.mem s.regs.rsi v 1 0 (by decide) (by decide)
    change (t.mem.writeN _ _ 1).read _ = _
    simpa [v,readByte,Value.trunc,Size.mask,truncate_byte,BitVec.setWidth_setWidth_of_le] using q

def sendLog (base : Val) (s : Cpu) :=
  sendStart base s ++ (firstOut base s ++ popLog base s.regs.rsp)

theorem sendPath (e : Entry os base s) (fit : (pointers s).fits) (h : Unmasked base s t) :
    ∃ u, Path base t (sendLog base s) u ∧ Returned s u 0 := by
  obtain ⟨_,start,r⟩ := beginSend e fit h
  obtain ⟨_,first,ready,zero,df,post⟩ := sendFirst e fit r
  obtain ⟨out,last,mem,sp,pc,live,nv,rv,forward⟩ := restorePath e ready
  refine ⟨out,start.trans (first.trans last),live,pc,sp,nv,forward.trans df,rv.trans zero,?_⟩
  rw [mem];exact post

#print axioms sendPath
end Quic.Unprotect.X86_64
