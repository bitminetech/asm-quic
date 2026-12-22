import Proofs.QuicRandomX86Advance
namespace Quic.Random.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.Random.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {win : Bool} {base : Val} {s t u : Cpu} {a : Val}


variable {off n k i j : Nat} {v : Cpu} {m l : Mem} {p x : Val}

structure Entered (win : Bool) (base : Val) (s t u : Cpu) : Prop where
  pc : u.rip = shaPC win base
  live : u.ms = none
  df : u.flags.df = false
  sp : u.regs.rsp = s.regs.rsp-208
  node : u.regs.r15 = s.regs.r15
  cursor : u.regs.rbp = t.regs.rbp
  count : u.regs.r12 = t.regs.r12
  arg : u.regs.rdi = buf s
  dst : u.regs.rsi = digestPtr s
  ret : continuation u = base+144
  data : Ready s t u.mem

def callLog (base sp : Val) : List Event :=
  [⟨base+129,5,[]⟩,⟨base+134,5,[]⟩,⟨base+139,5,[(.write,sp-208,8)]⟩]

def called (win : Bool) (base : Val) (s t : Cpu) : Cpu :=
  {t with regs := {t.regs with rsp := s.regs.rsp-208, rdi := buf s, rsi := digestPtr s}
          rip := shaPC win base
          mem := t.mem.writeSize .q (s.regs.rsp-208) (base+144)}

theorem call (e : Entry win base s) (h : Incremented base s t u) :
    Path base u (callLog base s.regs.rsp) (called win base s u) ∧ Entered win base s t (called win base s u) := by
  have code := h.data.stable.code e
  have p := single129 code h.pc h.live
  let v := op129 u
  let w := op134 v
  have pc : u.rip = base+129 := h.pc
  have pc' : v.rip = base+134 := by change u.rip+5 = _;rw [pc,BitVec.add_assoc];rfl
  have pc'' : w.rip = base+139 := by change v.rip+5 = _;rw [pc',BitVec.add_assoc];rfl
  have q := single134 (s:=v) code pc' h.live
  have resume : w.rip+5#64 = base+144 := by rw [pc'',BitVec.add_assoc];rfl
  have can : canonical (shaPC win base) = true :=
    e.shaCanonical _ (by unfold Native.inside;have : 0 < Crypto.X86_64.image.size := (by decide +kernel);omega)
  have sp : w.regs.rsp - 8 = s.regs.rsp-208 := by
    change u.regs.rsp-8 = _
    rw [h.sp,BitVec.sub_sub];rfl
  have exec : step ⟨.call (.rel (disp win)),5⟩ w = called win base s u := by
    rw [call_effect w _ h.live (by rw [resume];exact can),resume]
    simp only [Cpu.push,Cpu.setRip,Cpu.writeMem,Cpu.setReg,Regs.set,Regs.get]
    simp [called,w,v,op134,op129,h.sp,buf,digestPtr,BitVec.sub_eq_add_neg,BitVec.add_assoc,shaPC]
    <;> rfl
  have r := one (s:=w) (off:=139) code (by decide +kernel) pc'' h.live (dec139 win) exec
  unfold observe at r
  rw [pc'',sp] at r
  exact ⟨p.trans (q.trans r),rfl,h.live,h.df,rfl,h.node,h.cursor,h.count,rfl,rfl,read_write_word _ _ _,
    h.data.call e (base+144)⟩


def prepareLog (base : Val) (s : Cpu) :=
  (testLog base ++ inputLog base s) ++
    ([⟨base+119,3,[]⟩,⟨base+122,7,[(.write,counter s,8)]⟩] ++ callLog base s.regs.rsp)

theorem enter (e : Entry win base s) (h : Head base s off n t) (pos : 0 < n) :
    ∃ u, Path base t (prepareLog base s) u ∧ Entered win base s t u := by
  obtain ⟨_,p,h',eq⟩ := inputs e h pos
  obtain ⟨_,q,g⟩ := increment e h' eq
  obtain ⟨r,k⟩ := call e g
  exact ⟨_,p.trans (q.trans r),k⟩

#print axioms enter
end Quic.Random.X86_64
