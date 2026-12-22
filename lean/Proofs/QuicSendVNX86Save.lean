import Proofs.QuicSendVNX86Test
namespace Quic.SendVN.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.SendVN.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}

variable {src : Val} {n : Nat} {before : View}

def saveLogAt (base sp : Val) (i : Nat) : List Event :=
  [⟨offset base i,5,[(.write,sp+32,8)]⟩,⟨offset base (i+5),4,[]⟩,
   ⟨offset base (i+9),5,[(.write,sp+40,8)]⟩,⟨offset base (i+14),5,[]⟩,
   ⟨offset base (i+19),5,[(.write,sp-8,8)]⟩]

structure Saved (base : Val) (s t u : Cpu) (before : View) (src : Val) (k n ret : Nat) : Prop where
  enter : CopyStart base s u before src k n ret
  finish : u.mem.readSize .q (spillAddress s 12) = offset (offset (data s).slot k) n
  saved : u.mem.readSize .q (spillAddress s 17) = t.mem.readSize .q (spillAddress s 17)
  same : ∀ a, stackFree s a → u.mem.read a = t.mem.read a

theorem enter130 (e : Entry os base s) (h : At base s t 130 before)
    (dst : t.regs.rdi = offset (data s).slot k) (sr : t.regs.rsi = src)
    (amt : t.regs.rdx = BitVec.ofNat 64 n)
    (al : alignedPair (offset (data s).slot k) src) :
    ∃ u, Path base t (saveLogAt base (s.regs.rsp-136) 130) u ∧ Saved base s t u before src k n 154 := by
  let z130 := t
  have pc130 : z130.rip = base+130 := h.pc
  have code := h.ready.stable.code e
  have p130 := single130 (s:=z130) code pc130 h.live
  let z135 := op130 z130
  have pc135 : z135.rip = base+135 := by
    change z130.rip+5 = _
    rw [pc130,BitVec.add_assoc];rfl
  have addr : t.regs.rsp+32 = spillAddress s 13 := by rw [h.sp];unfold spillAddress;bv_omega
  have m1 : z135.mem = t.mem.writeSize .q (spillAddress s 13) (BitVec.ofNat 64 n) := by
    change t.mem.writeSize .q (t.regs.rsp+32) t.regs.rdx = _
    rw [addr,amt]
  have r1 : Ready s z135.mem before := by
    rw [m1];exact h.ready.spill e (by decide) (by decide) _
  have p135 := single135 (s:=z135) (r1.stable.code e) pc135 h.live
  let z139 := op135 z135
  have pc139 : z139.rip = base+139 := by
    change z135.rip+4 = _
    rw [pc135,BitVec.add_assoc];rfl
  have p139 := single139 (s:=z139) (r1.stable.code e) pc139 h.live
  let z144 := op139 z139
  have pc144 : z144.rip = base+144 := by
    change z139.rip+5 = _
    rw [pc139,BitVec.add_assoc];rfl
  have endPtr : t.regs.rsp+40 = spillAddress s 12 := by rw [h.sp];unfold spillAddress;bv_omega
  have m2 : z144.mem = z135.mem.writeSize .q (spillAddress s 12) (offset (offset (data s).slot k) n) := by
    change z135.mem.writeSize .q (t.regs.rsp+40) (t.regs.rdi+t.regs.rdx) = _
    rw [endPtr,dst,amt];rfl
  have r2 : Ready s z144.mem before := by
    rw [m2];exact r1.spill e (by decide) (by decide) _
  have p144 := single144 (s:=z144) (r2.stable.code e) pc144 h.live
  let z149 := op144 z144
  have pc149 : z149.rip = base+149 := by
    change z144.rip+5 = _
    rw [pc144,BitVec.add_assoc];rfl
  have path := p130.trans (p135.trans (p139.trans (p144)))
  let f := z149
  have ret : f.rip+5#64 = base+154 := by rw [show f.rip = _ from pc149,BitVec.add_assoc];rfl
  have can : canonical (copyPC base) = true := by
    simpa [offset] using (e.copySeparate 0 (by decide)).2
  have st : f.regs.rsp-8 = spillAddress s 18 := by
    change t.regs.rsp-8 = _
    rw [h.sp,BitVec.sub_sub];rfl
  let out := {f with regs := {f.regs with rsp := spillAddress s 18}, rip := copyPC base, mem := f.mem.writeSize .q (spillAddress s 18) (base+154)}
  have target : f.rip+5#64+(-55242) = copyPC base := by
    rw [ret,BitVec.add_assoc,copyPC,BitVec.sub_eq_add_neg];rfl
  have exec : step ⟨.call (.rel (-55242)),5⟩ f = out := by
    rw [call_effect f _ h.live (by rw [target];exact can),target,ret]
    simp only [Cpu.push,Cpu.setRip,Cpu.writeMem,Cpu.setReg,Regs.set,Regs.get]
    rw [show f.regs.rsp-BitVec.ofNat 64 Size.q.bytes = spillAddress s 18 from st]
    rfl
  have jump := one (s:=f) (off:=149) (r2.stable.code e) (by decide +kernel) pc149 h.live dec149 exec
  unfold observe at jump
  have pc : f.rip = base+149 := pc149
  rw [pc] at jump
  have trace : Path base t (saveLogAt base (s.regs.rsp-136) 130) out := by
    rw [← h.sp];exact path.trans jump
  have m3 : out.mem = z144.mem.writeSize .q (spillAddress s 18) (base+154) := rfl
  refine ⟨out,trace,⟨⟨rfl,h.live,h.df,rfl,h.bp,h.event,h.size,h.scratch,h.node,
    r2.spill e (by decide) (by decide) _,dst,sr,addr,?_,read_write_word _ _ _,by decide,al⟩,?_,?_,?_⟩⟩
  · rw [m3,read_other_word e _ _ (by decide) (by decide) (by decide),m2,
      read_other_word e _ _ (by decide) (by decide) (by decide),m1,read_write_word]
  · rw [m3,read_other_word e _ _ (by decide) (by decide) (by decide),m2,read_write_word]
  · rw [m3,read_other_word e _ _ (by decide) (by decide) (by decide),m2,
      read_other_word e _ _ (by decide) (by decide) (by decide),m1,
      read_other_word e _ _ (by decide) (by decide) (by decide)]
  · intro a ha
    rw [m3,m2,m1]
    exact (writeN_outside _ _ _ _ 8 (spillApart e (i:=18) (by decide) (by decide) (.inl ha))).trans
      ((writeN_outside _ _ _ _ 8 (spillApart e (i:=12) (by decide) (by decide) (.inl ha))).trans
        (writeN_outside _ _ _ _ 8 (spillApart e (i:=13) (by decide) (by decide) (.inl ha))))

theorem enter311 (e : Entry os base s) (h : At base s t 311 before)
    (dst : t.regs.rdi = offset (data s).slot k) (sr : t.regs.rsi = src)
    (amt : t.regs.rdx = BitVec.ofNat 64 n)
    (al : alignedPair (offset (data s).slot k) src) :
    ∃ u, Path base t (saveLogAt base (s.regs.rsp-136) 311) u ∧ Saved base s t u before src k n 335 := by
  let z311 := t
  have pc311 : z311.rip = base+311 := h.pc
  have code := h.ready.stable.code e
  have p311 := single311 (s:=z311) code pc311 h.live
  let z316 := op311 z311
  have pc316 : z316.rip = base+316 := by
    change z311.rip+5 = _
    rw [pc311,BitVec.add_assoc];rfl
  have addr : t.regs.rsp+32 = spillAddress s 13 := by rw [h.sp];unfold spillAddress;bv_omega
  have m1 : z316.mem = t.mem.writeSize .q (spillAddress s 13) (BitVec.ofNat 64 n) := by
    change t.mem.writeSize .q (t.regs.rsp+32) t.regs.rdx = _
    rw [addr,amt]
  have r1 : Ready s z316.mem before := by
    rw [m1];exact h.ready.spill e (by decide) (by decide) _
  have p316 := single316 (s:=z316) (r1.stable.code e) pc316 h.live
  let z320 := op316 z316
  have pc320 : z320.rip = base+320 := by
    change z316.rip+4 = _
    rw [pc316,BitVec.add_assoc];rfl
  have p320 := single320 (s:=z320) (r1.stable.code e) pc320 h.live
  let z325 := op320 z320
  have pc325 : z325.rip = base+325 := by
    change z320.rip+5 = _
    rw [pc320,BitVec.add_assoc];rfl
  have endPtr : t.regs.rsp+40 = spillAddress s 12 := by rw [h.sp];unfold spillAddress;bv_omega
  have m2 : z325.mem = z316.mem.writeSize .q (spillAddress s 12) (offset (offset (data s).slot k) n) := by
    change z316.mem.writeSize .q (t.regs.rsp+40) (t.regs.rdi+t.regs.rdx) = _
    rw [endPtr,dst,amt];rfl
  have r2 : Ready s z325.mem before := by
    rw [m2];exact r1.spill e (by decide) (by decide) _
  have p325 := single325 (s:=z325) (r2.stable.code e) pc325 h.live
  let z330 := op325 z325
  have pc330 : z330.rip = base+330 := by
    change z325.rip+5 = _
    rw [pc325,BitVec.add_assoc];rfl
  have path := p311.trans (p316.trans (p320.trans (p325)))
  let f := z330
  have ret : f.rip+5#64 = base+335 := by rw [show f.rip = _ from pc330,BitVec.add_assoc];rfl
  have can : canonical (copyPC base) = true := by
    simpa [offset] using (e.copySeparate 0 (by decide)).2
  have st : f.regs.rsp-8 = spillAddress s 18 := by
    change t.regs.rsp-8 = _
    rw [h.sp,BitVec.sub_sub];rfl
  let out := {f with regs := {f.regs with rsp := spillAddress s 18}, rip := copyPC base, mem := f.mem.writeSize .q (spillAddress s 18) (base+335)}
  have target : f.rip+5#64+(-55423) = copyPC base := by
    rw [ret,BitVec.add_assoc,copyPC,BitVec.sub_eq_add_neg];rfl
  have exec : step ⟨.call (.rel (-55423)),5⟩ f = out := by
    rw [call_effect f _ h.live (by rw [target];exact can),target,ret]
    simp only [Cpu.push,Cpu.setRip,Cpu.writeMem,Cpu.setReg,Regs.set,Regs.get]
    rw [show f.regs.rsp-BitVec.ofNat 64 Size.q.bytes = spillAddress s 18 from st]
    rfl
  have jump := one (s:=f) (off:=330) (r2.stable.code e) (by decide +kernel) pc330 h.live dec330 exec
  unfold observe at jump
  have pc : f.rip = base+330 := pc330
  rw [pc] at jump
  have trace : Path base t (saveLogAt base (s.regs.rsp-136) 311) out := by
    rw [← h.sp];exact path.trans jump
  have m3 : out.mem = z325.mem.writeSize .q (spillAddress s 18) (base+335) := rfl
  refine ⟨out,trace,⟨⟨rfl,h.live,h.df,rfl,h.bp,h.event,h.size,h.scratch,h.node,
    r2.spill e (by decide) (by decide) _,dst,sr,addr,?_,read_write_word _ _ _,by decide,al⟩,?_,?_,?_⟩⟩
  · rw [m3,read_other_word e _ _ (by decide) (by decide) (by decide),m2,
      read_other_word e _ _ (by decide) (by decide) (by decide),m1,read_write_word]
  · rw [m3,read_other_word e _ _ (by decide) (by decide) (by decide),m2,read_write_word]
  · rw [m3,read_other_word e _ _ (by decide) (by decide) (by decide),m2,
      read_other_word e _ _ (by decide) (by decide) (by decide),m1,
      read_other_word e _ _ (by decide) (by decide) (by decide)]
  · intro a ha
    rw [m3,m2,m1]
    exact (writeN_outside _ _ _ _ 8 (spillApart e (i:=18) (by decide) (by decide) (.inl ha))).trans
      ((writeN_outside _ _ _ _ 8 (spillApart e (i:=12) (by decide) (by decide) (.inl ha))).trans
        (writeN_outside _ _ _ _ 8 (spillApart e (i:=13) (by decide) (by decide) (.inl ha))))

end Quic.SendVN.X86_64
