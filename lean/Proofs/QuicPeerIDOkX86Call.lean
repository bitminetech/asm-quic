import Proofs.QuicPeerIDOkX86Packed
namespace Quic.PeerIDOk.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.PeerIDOk.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {win : Bool} {base : Val} {s t u : Cpu} {a : Val}


variable {i j k n : Nat} {m l : Mem} {q : Bool} {v p x : Val}

def callLog (base : Val) (s : Cpu) (q : Bool) : List Event :=
  if q then [⟨base+75,8,[(.write,loc s 240,8)]⟩,⟨base+83,4,[]⟩,
    ⟨base+87,8,[(.write,loc s 248,8)]⟩,⟨base+95,8,[]⟩,
    ⟨base+103,5,[(.write,spillAddress s 44,8)]⟩]
  else [⟨base+193,8,[(.write,loc s 240,8)]⟩,⟨base+201,4,[]⟩,
    ⟨base+205,8,[(.write,loc s 248,8)]⟩,⟨base+213,8,[]⟩,
    ⟨base+221,5,[(.write,spillAddress s 44,8)]⟩]

theorem callShort (e : Entry win base s) (h : Aligned base s t true) :
    ∃ u, Path base t (callLog base s true) u ∧ CopyStart base s u true := by
  have pc : t.rip = base+75 := h.pc
  have p := single75 (h.stable.code e) pc h.live
  rw [h.sp] at p
  let v := op75 t
  have mv : v.mem = t.mem.writeSize .q (loc s 240) (BitVec.ofNat 64 (size s)) := by
    change t.mem.writeSize .q (t.regs.rsp+240) t.regs.rdx = _
    rw [h.sp,h.amount];rfl
  have pv : Packed s v.mem true := by
    rw [mv]
    exact Packed.write ⟨h.stable,h.header⟩ e (by decide) (by decide) _
  have pb : v.rip = base+83 := by change t.rip+8 = _;rw [pc,BitVec.add_assoc];rfl
  have p1 := single83 (pv.stable.code e) pb h.live
  let w := op83 v
  have pc' : w.rip = base+87 := by change v.rip+4 = _;rw [pb,BitVec.add_assoc];rfl
  have p2 := single87 (s:=w) (pv.stable.code e) pc' h.live
  have sw : w.regs.rsp = s.regs.rsp-344 := h.sp
  rw [sw] at p2
  let y := op87 w
  have my : y.mem = v.mem.writeSize .q (loc s 248) w.regs.rcx := by
    change v.mem.writeSize .q (w.regs.rsp+248) w.regs.rcx = _
    rw [sw];rfl
  have py : Packed s y.mem true := by rw [my];exact pv.write e (by decide) (by decide) _
  have pd : y.rip = base+95 := by change w.rip+8 = _;rw [pc',BitVec.add_assoc];rfl
  have p3 := single95 (py.stable.code e) pd h.live
  let f := op95 y
  have pf : f.rip = base+103 := by change y.rip+8 = _;rw [pd,BitVec.add_assoc];rfl
  have ret : f.rip+5#64 = base+108 := by rw [pf,BitVec.add_assoc];rfl
  have can : canonical (copyPC base) = true := by
    simpa [offset] using (e.copySeparate 0 (by decide)).2
  have sp : f.regs.rsp-8 = spillAddress s 44 := by
    change t.regs.rsp-8 = _
    rw [h.sp,BitVec.sub_sub];rfl
  let out := {f with regs := {f.regs with rsp := spillAddress s 44}, rip := copyPC base, mem := f.mem.writeSize .q (spillAddress s 44) (base+108)}
  have target : f.rip+5#64+(-9404) = copyPC base := by
    rw [ret,BitVec.add_assoc,copyPC,BitVec.sub_eq_add_neg];rfl
  have exec : step ⟨.call (.rel (-9404)),5⟩ f = out := by
    rw [call_effect f _ h.live (by rw [target];exact can),target,ret]
    simp only [Cpu.push,Cpu.setRip,Cpu.writeMem,Cpu.setReg,Regs.set,Regs.get]
    rw [show f.regs.rsp-BitVec.ofNat 64 Size.q.bytes = spillAddress s 44 from sp]
    rfl
  have jump := one (s:=f) (off:=103) (py.stable.code e) (by decide +kernel) pf h.live (dec103 win) exec
  unfold observe at jump
  rw [pf,sp] at jump
  refine ⟨out,p.trans (p1.trans (p2.trans (p3.trans jump))),rfl,h.live,h.df,rfl,h.bp,h.count,
    h.mode,h.src,h.dst,?_,?_,read_write_word _ _ _,py.call e _⟩
  · change t.regs.rsp+240 = _
    rw [h.sp];rfl
  · change (y.mem.writeSize .q (spillAddress s 44) _).readSize .q _ = _
    rw [returnWord e (by decide),my,otherWord e (by decide) (by decide) (by decide),mv,read_write_word]

theorem callLong (e : Entry win base s) (h : Aligned base s t false) :
    ∃ u, Path base t (callLog base s false) u ∧ CopyStart base s u false := by
  have pc : t.rip = base+193 := h.pc
  have p := single193 (h.stable.code e) pc h.live
  rw [h.sp] at p
  let v := op193 t
  have mv : v.mem = t.mem.writeSize .q (loc s 240) (BitVec.ofNat 64 (size s)) := by
    change t.mem.writeSize .q (t.regs.rsp+240) t.regs.rdx = _
    rw [h.sp,h.amount];rfl
  have pv : Packed s v.mem false := by
    rw [mv]
    exact Packed.write ⟨h.stable,h.header⟩ e (by decide) (by decide) _
  have pb : v.rip = base+201 := by change t.rip+8 = _;rw [pc,BitVec.add_assoc];rfl
  have p1 := single201 (pv.stable.code e) pb h.live
  let w := op201 v
  have pc' : w.rip = base+205 := by change v.rip+4 = _;rw [pb,BitVec.add_assoc];rfl
  have p2 := single205 (s:=w) (pv.stable.code e) pc' h.live
  have sw : w.regs.rsp = s.regs.rsp-344 := h.sp
  rw [sw] at p2
  let y := op205 w
  have my : y.mem = v.mem.writeSize .q (loc s 248) w.regs.rcx := by
    change v.mem.writeSize .q (w.regs.rsp+248) w.regs.rcx = _
    rw [sw];rfl
  have py : Packed s y.mem false := by rw [my];exact pv.write e (by decide) (by decide) _
  have pd : y.rip = base+213 := by change w.rip+8 = _;rw [pc',BitVec.add_assoc];rfl
  have p3 := single213 (py.stable.code e) pd h.live
  let f := op213 y
  have pf : f.rip = base+221 := by change y.rip+8 = _;rw [pd,BitVec.add_assoc];rfl
  have ret : f.rip+5#64 = base+226 := by rw [pf,BitVec.add_assoc];rfl
  have can : canonical (copyPC base) = true := by
    simpa [offset] using (e.copySeparate 0 (by decide)).2
  have sp : f.regs.rsp-8 = spillAddress s 44 := by
    change t.regs.rsp-8 = _
    rw [h.sp,BitVec.sub_sub];rfl
  let out := {f with regs := {f.regs with rsp := spillAddress s 44}, rip := copyPC base, mem := f.mem.writeSize .q (spillAddress s 44) (base+226)}
  have target : f.rip+5#64+(-9522) = copyPC base := by
    rw [ret,BitVec.add_assoc,copyPC,BitVec.sub_eq_add_neg];rfl
  have exec : step ⟨.call (.rel (-9522)),5⟩ f = out := by
    rw [call_effect f _ h.live (by rw [target];exact can),target,ret]
    simp only [Cpu.push,Cpu.setRip,Cpu.writeMem,Cpu.setReg,Regs.set,Regs.get]
    rw [show f.regs.rsp-BitVec.ofNat 64 Size.q.bytes = spillAddress s 44 from sp]
    rfl
  have jump := one (s:=f) (off:=221) (py.stable.code e) (by decide +kernel) pf h.live (dec221 win) exec
  unfold observe at jump
  rw [pf,sp] at jump
  refine ⟨out,p.trans (p1.trans (p2.trans (p3.trans jump))),rfl,h.live,h.df,rfl,h.bp,h.count,
    h.mode,h.src,h.dst,?_,?_,read_write_word _ _ _,py.call e _⟩
  · change t.regs.rsp+240 = _
    rw [h.sp];rfl
  · change (y.mem.writeSize .q (spillAddress s 44) _).readSize .q _ = _
    rw [returnWord e (by decide),my,otherWord e (by decide) (by decide) (by decide),mv,read_write_word]

theorem callPath (e : Entry win base s) (h : Aligned base s t q) :
    ∃ u, Path base t (callLog base s q) u ∧ CopyStart base s u q := by
  cases q
  · exact callLong e h
  · exact callShort e h

end Quic.PeerIDOk.X86_64
