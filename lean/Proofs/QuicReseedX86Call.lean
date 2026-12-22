import Proofs.QuicReseedX86Inputs
namespace Quic.Reseed.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.Reseed.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {win : Bool} {base : Val} {s t u : Cpu} {a : Val}


structure Entered (win : Bool) (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = shaPC win base
  live : t.ms = none
  sp : t.regs.rsp = s.regs.rsp-192
  arg : t.regs.rdi = block s
  dst : t.regs.rsi = key s
  ret : continuation t = base+144
  data : Stage s t.mem 11

def callLog (base sp : Val) : List Event :=
  [⟨base+127,5,[]⟩,⟨base+132,7,[]⟩,⟨base+139,5,[(.write,sp-192,8)]⟩]

def called (win : Bool) (base : Val) (s t : Cpu) : Cpu :=
  {t with regs := {t.regs with rsp := s.regs.rsp-192, rdi := block s, rsi := key s}
          rip := shaPC win base
          mem := t.mem.writeSize .q (s.regs.rsp-192) (base+144)}

theorem call (e : Entry win base s) (h : At s t base 127 11) :
    Path base t (callLog base s.regs.rsp) (called win base s t) ∧ Entered win base s (called win base s t) := by
  have code := h.data.code e
  have p := single127 code h.pc h.live
  let v := op127 t
  let w := op132 v
  have pc : t.rip = base+127 := h.pc
  have pc' : v.rip = base+132 := by change t.rip+5 = _;rw [pc,BitVec.add_assoc];rfl
  have pc'' : w.rip = base+139 := by change v.rip+7 = _;rw [pc',BitVec.add_assoc];rfl
  have q := single132 (s:=v) code pc' h.live
  have resume : w.rip+5#64 = base+144 := by rw [pc'',BitVec.add_assoc];rfl
  have can : canonical (shaPC win base) = true :=
    e.shaCanonical _ (by unfold Native.inside;have : 0 < Crypto.X86_64.image.size := (by decide +kernel);omega)
  have sp : w.regs.rsp - 8 = s.regs.rsp-192 := by
    change t.regs.rsp-8 = _
    rw [h.sp,BitVec.sub_sub];rfl
  have exec : step ⟨.call (.rel (disp win)),5⟩ w = called win base s t := by
    rw [call_effect w _ h.live (by rw [resume];exact can),resume]
    simp only [Cpu.push,Cpu.setRip,Cpu.writeMem,Cpu.setReg,Regs.set,Regs.get]
    simp [called,w,v,op132,op127,h.sp,h.keyReg,key,block,BitVec.sub_eq_add_neg,BitVec.add_assoc,shaPC]
    <;> rfl
  have r := one (s:=w) (off:=139) code (by decide +kernel) pc'' h.live (dec139 win) exec
  unfold observe at r
  rw [pc'',sp] at r
  exact ⟨p.trans (q.trans r),rfl,h.live,rfl,rfl,rfl,read_write_word _ _ _,
    h.data.write e (v:=base+144) 24 (by decide) (by decide) (by omega)⟩

def pre (base : Val) (s : Cpu) :=
  (saveLog base s.regs.rsp 6 ++ [⟨base+10,7,[]⟩]) ++ (inputLog base s ++ callLog base s.regs.rsp)

theorem enter (e : Entry win base s) : ∃ t, Path base s (pre base s) t ∧ Entered win base s t := by
  obtain ⟨_,q,h⟩ := inputs e
  obtain ⟨r,g⟩ := call e h
  exact ⟨_,(prefixPath e).trans (q.trans r),g⟩

end Quic.Reseed.X86_64
