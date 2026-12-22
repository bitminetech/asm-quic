import Proofs.QuicSendVNX86Save
namespace Quic.SendVN.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.SendVN.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}

variable {src : Val} {n : Nat} {before : View}

def resumeLog (base sp : Val) (i : Nat) : List Event :=
  [⟨offset base i,5,[(.read,sp+32,8)]⟩,⟨offset base (i+5),5,[(.read,sp+40,8)]⟩,
    ⟨offset base (i+10),2,[]⟩]

theorem resume154 (e : Entry os base s) (h : At base s t 154 before) :
    ∃ u, Path base t (resumeLog base (s.regs.rsp-136) 154) u ∧ At base s u 174 before ∧
      u.regs.rax = t.mem.readSize .q (spillAddress s 12) ∧ u.mem = t.mem := by
  let z154 := t
  have pc154 : z154.rip = base+154 := h.pc
  have code := h.ready.stable.code e
  have p154 := single154 (s:=z154) code pc154 h.live
  let z159 := op154 z154
  have pc159 : z159.rip = base+159 := by
    change z154.rip+5 = _
    rw [pc154,BitVec.add_assoc];rfl
  have p159 := single159 (s:=z159) code pc159 h.live
  let z164 := op159 z159
  have pc164 : z164.rip = base+164 := by
    change z159.rip+5 = _
    rw [pc159,BitVec.add_assoc];rfl
  have path := p154.trans (p159)
  have target : z164.rip+2#64+8#64 = base+174 := by
    rw [pc164,BitVec.add_assoc,BitVec.add_assoc];rfl
  have jump := single164 (s:=z164) code pc164 h.live (by rw [target];exact e.codeValid 174 (by decide))
  have trace : Path base t (resumeLog base (s.regs.rsp-136) 154) (op164 z164) := by
    rw [← h.sp];exact path.trans jump
  refine ⟨_,trace,⟨target,h.live,h.df,h.sp,h.bp,h.event,h.size,h.scratch,h.node,h.ready⟩,?_,rfl⟩
  change t.mem.readSize .q (t.regs.rsp+40) = _
  rw [h.sp,show s.regs.rsp-136+40 = spillAddress s 12 by unfold spillAddress;bv_omega]

theorem resume335 (e : Entry os base s) (h : At base s t 335 before) :
    ∃ u, Path base t (resumeLog base (s.regs.rsp-136) 335) u ∧ At base s u 355 before ∧
      u.regs.rax = t.mem.readSize .q (spillAddress s 12) ∧ u.mem = t.mem := by
  let z335 := t
  have pc335 : z335.rip = base+335 := h.pc
  have code := h.ready.stable.code e
  have p335 := single335 (s:=z335) code pc335 h.live
  let z340 := op335 z335
  have pc340 : z340.rip = base+340 := by
    change z335.rip+5 = _
    rw [pc335,BitVec.add_assoc];rfl
  have p340 := single340 (s:=z340) code pc340 h.live
  let z345 := op340 z340
  have pc345 : z345.rip = base+345 := by
    change z340.rip+5 = _
    rw [pc340,BitVec.add_assoc];rfl
  have path := p335.trans (p340)
  have target : z345.rip+2#64+8#64 = base+355 := by
    rw [pc345,BitVec.add_assoc,BitVec.add_assoc];rfl
  have jump := single345 (s:=z345) code pc345 h.live (by rw [target];exact e.codeValid 355 (by decide))
  have trace : Path base t (resumeLog base (s.regs.rsp-136) 335) (op345 z345) := by
    rw [← h.sp];exact path.trans jump
  refine ⟨_,trace,⟨target,h.live,h.df,h.sp,h.bp,h.event,h.size,h.scratch,h.node,h.ready⟩,?_,rfl⟩
  change t.mem.readSize .q (t.regs.rsp+40) = _
  rw [h.sp,show s.regs.rsp-136+40 = spillAddress s 12 by unfold spillAddress;bv_omega]

theorem transfer119 (e : Entry os base s) (h : At base s t 119 before)
    (dst : t.regs.rdi = offset (data s).slot k) (sr : t.regs.rsi = src)
    (amt : t.regs.rdx = BitVec.ofNat 64 n)
    (al : alignedPair (offset (data s).slot k) src) (g : Range s src k n) :
    ∃ a b u, Path base t (testLog base 119 ++ saveLogAt base (s.regs.rsp-136) 130) a ∧
      Quic.Copy.X86_64.Executes (copyPC base) (copyLog base s src k n) a b ∧
      Path base b (resumeLog base (s.regs.rsp-136) 154) u ∧
      At base s u 174 before ∧ u.regs.rax = offset (offset (data s).slot k) n ∧
      u.mem.readSize .q (spillAddress s 17) = t.mem.readSize .q (spillAddress s 17) ∧
      collect u.mem.read (offset (data s).slot k) n = collect s.mem.read src n ∧
      Changed (stackFree s) (offset (data s).slot k) n t.mem.read u.mem.read := by
  obtain ⟨v,p,test⟩ := aligned119 e h (by rw [dst,sr];exact al)
  obtain ⟨a,q,save⟩ := enter130 e test.atSite (test.dst.trans dst) (test.src.trans sr) (test.count.trans amt) al
  obtain ⟨b,r,post,copy,bytes,keep⟩ := copied e save.enter g
  obtain ⟨u,f,out,finish,same⟩ := resume154 e post
  refine ⟨a,b,u,p.trans q,r,f,out,finish.trans ((keep 12 (by decide)).trans save.finish),?_,?_,?_⟩
  · rw [same,keep 17 (by decide),save.saved,test.same]
  · rw [same,bytes]
  · intro x free sep
    rw [same,copyOutside copy sep,save.same x free,test.same]

theorem transfer300 (e : Entry os base s) (h : At base s t 300 before)
    (dst : t.regs.rdi = offset (data s).slot k) (sr : t.regs.rsi = src)
    (amt : t.regs.rdx = BitVec.ofNat 64 n)
    (al : alignedPair (offset (data s).slot k) src) (g : Range s src k n) :
    ∃ a b u, Path base t (testLog base 300 ++ saveLogAt base (s.regs.rsp-136) 311) a ∧
      Quic.Copy.X86_64.Executes (copyPC base) (copyLog base s src k n) a b ∧
      Path base b (resumeLog base (s.regs.rsp-136) 335) u ∧
      At base s u 355 before ∧ u.regs.rax = offset (offset (data s).slot k) n ∧
      u.mem.readSize .q (spillAddress s 17) = t.mem.readSize .q (spillAddress s 17) ∧
      collect u.mem.read (offset (data s).slot k) n = collect s.mem.read src n ∧
      Changed (stackFree s) (offset (data s).slot k) n t.mem.read u.mem.read := by
  obtain ⟨v,p,test⟩ := aligned300 e h (by rw [dst,sr];exact al)
  obtain ⟨a,q,save⟩ := enter311 e test.atSite (test.dst.trans dst) (test.src.trans sr) (test.count.trans amt) al
  obtain ⟨b,r,post,copy,bytes,keep⟩ := copied e save.enter g
  obtain ⟨u,f,out,finish,same⟩ := resume335 e post
  refine ⟨a,b,u,p.trans q,r,f,out,finish.trans ((keep 12 (by decide)).trans save.finish),?_,?_,?_⟩
  · rw [same,keep 17 (by decide),save.saved,test.same]
  · rw [same,bytes]
  · intro x free sep
    rw [same,copyOutside copy sep,save.same x free,test.same]

end Quic.SendVN.X86_64
