import Proofs.QuicPeerIDOkX86Mark
namespace Quic.PeerIDOk.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.PeerIDOk.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {win : Bool} {base : Val} {s t u : Cpu} {a : Val}


variable {i j k n : Nat} {m l : Mem} {q : Bool} {v p x : Val}

def enterLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+252,8,[(.write,loc s 190,1)]⟩,⟨base+260,8,[(.write,loc s 191,1)]⟩,
   ⟨base+268,5,[]⟩,⟨base+273,8,[]⟩,⟨base+281,5,[(.write,spillAddress s 44,8)]⟩]

theorem enter (e : Entry win base s) (h : Long base s t) :
    ∃ u, Path base t (enterLog base s) u ∧ Entered win base s u := by
  have p := single252 (h.stable.code e) h.pc h.live
  rw [h.sp] at p
  let y := op252 t
  have py : y.rip = base+260 := by change t.rip+8#64 = _;rw [h.pc,BitVec.add_assoc];rfl
  have my : y.mem = t.mem.writeSize .b (loc s 190) 18 := by
    change t.mem.writeSize .b (t.regs.rsp+190) 18 = _
    rw [h.sp];rfl
  have sy : Stable s y.mem := by rw [my];exact h.stable.byte e (by decide) _
  have l := single260 (sy.code e) py h.live
  rw [show y.regs.rsp = s.regs.rsp-344 from h.sp] at l
  let z := op260 y
  have pz : z.rip = base+268 := by change y.rip+8#64 = _;rw [py,BitVec.add_assoc];rfl
  have mz : z.mem = y.mem.writeSize .b (loc s 191) 32 := by
    change y.mem.writeSize .b (t.regs.rsp+191) 32 = _
    rw [h.sp];rfl
  have sz : Stable s z.mem := by rw [mz];exact sy.byte e (by decide) _
  have r := single268 (sz.code e) pz h.live
  let w := op268 z
  have pw : w.rip = base+273 := by change z.rip+5#64 = _;rw [pz,BitVec.add_assoc];rfl
  have j := single273 (s:=w) (sz.code e) pw h.live
  let f := op273 w
  have pf : f.rip = base+281 := by change w.rip+8#64 = _;rw [pw,BitVec.add_assoc];rfl
  have ret : f.rip+5#64 = base+286 := by rw [pf,BitVec.add_assoc];rfl
  have can : canonical (shaPC win base) = true :=
    e.shaCanonical _ (by unfold Native.inside;have : 0 < Crypto.X86_64.image.size := (by decide +kernel);omega)
  have sp : f.regs.rsp-8 = spillAddress s 44 := by
    change t.regs.rsp-8 = _
    rw [h.sp,BitVec.sub_sub];rfl
  let out := {f with regs := {f.regs with rsp := spillAddress s 44}, rip := shaPC win base, mem := f.mem.writeSize .q (spillAddress s 44) (base+286)}
  have exec : step ⟨.call (.rel (disp win)),5⟩ f = out := by
    rw [call_effect f _ h.live (by rw [ret];exact can),ret]
    simp only [Cpu.push,Cpu.setRip,Cpu.writeMem,Cpu.setReg,Regs.set,Regs.get]
    rw [show f.regs.rsp-BitVec.ofNat 64 Size.q.bytes = spillAddress s 44 from sp]
    rfl
  have jump := one (s:=f) (off:=281) (sz.code e) (by decide +kernel) pf h.live (dec281 win) exec
  unfold observe at jump
  rw [pf,sp] at jump
  have data : Marked s out.mem := by
    change Marked s (z.mem.writeSize .q (spillAddress s 44) (base+286))
    rw [mz,my];exact markedOk (t:=t) e h _
  refine ⟨out,p.trans (l.trans (r.trans (j.trans jump))),rfl,h.live,h.df,rfl,h.bp,?_,?_,
    read_write_word _ _ _,data.stable,data.headers,data.data,data.tag⟩
  · change t.regs.rsp+32 = _
    rw [h.sp,localBuf];rfl
  · change t.regs.rsp+192 = _
    rw [h.sp,localDigest];rfl

end Quic.PeerIDOk.X86_64
