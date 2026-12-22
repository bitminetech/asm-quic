import Proofs.QuicOnFinX86Result
namespace Quic.OnFin.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.OnFin.Registered
open Quic.HkdfExtract (atByte within inside plus)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}


open Quic.FinishedMac (Outside)
open Quic.ExpandLabel (collect collect_eq)
variable {link : LinkProfile}

def wipeLog (base sp : Val) : Nat → List Event
  | 0 => []
  | i+1 => [⟨base+176,9,[(.write,sp-168+BitVec.ofNat 64 (i+1)*8+24,8)]⟩,
    ⟨base+185,3,[]⟩,⟨base+188,2,[]⟩] ++ wipeLog base sp i

theorem wipeAddr (sp : Val) (hi : i < 8) :
    sp-168+BitVec.ofNat 64 (i+1)*8+24 = sp-BitVec.ofNat 64 (8*(17-i)) := by
  rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.add_assoc,BitVec.sub_eq_add_neg]
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem wipeFlag (f : Flags) (hi : i < 8) :
    Cc.ne.eval (Flags.dec .q (BitVec.ofNat 64 (i+1)) f) = decide (i ≠ 0) := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem wipe (e : Entry os base s) (h : Clearing base s t i) (hi : i ≤ 8) :
    ∃ u, Path base t (wipeLog base s.regs.rsp i) u ∧ Clearing base s u 0 := by
  induction i generalizing t with
  | zero => exact ⟨t,.done _,h⟩
  | succ i ih =>
    have pc : t.rip = base+176 := h.pc
    have p := single176 (s:=t) (h.clean.stable.code e) pc h.live
    rw [h.sp,h.index] at p
    let a := op176 t
    have clean : Clean s a.mem := by
      change Clean s (t.mem.writeSize .q (t.regs.rsp+t.regs.rcx*8+24) 0)
      rw [h.sp,h.index,wipeAddr _ hi]
      exact h.clean.write e (i:=17-i) (by omega) (by omega) 0
    have pa : a.rip = base+185 := by change t.rip+9 = _;rw [pc,BitVec.add_assoc];rfl
    have q := single185 (s:=a) (clean.stable.code e) pa h.live
    let b := op185 a
    have pb : b.rip = base+188 := by change a.rip+3 = _;rw [pa,BitVec.add_assoc];rfl
    have j := single188 (s:=b) (clean.stable.code e) pb h.live
    have flag : Cc.ne.eval b.flags = decide (i ≠ 0) := by
      change Cc.ne.eval (Flags.dec .q t.regs.rcx t.flags) = _
      rw [h.index,wipeFlag _ hi]
    have fall : b.rip+2#64 = base+190 := by rw [pb,BitVec.add_assoc];rfl
    have taken : b.rip+2#64+(-14) = base+176 := by rw [fall,BitVec.add_assoc];rfl
    have valid : canonical (base+176) = true := e.codeValid 176 (by decide)
    let c := {b with rip := base+(if i = 0 then 190 else 176)}
    have eq : op188 b = c := by
      by_cases z : i = 0
      · simp only [op188,flag,z,ne_eq,not_true,decide_false,Bool.false_eq_true,if_false,if_true,fall,c]
      · simp only [op188,flag,decide_eq_true z,if_true,Cpu.setRipChecked,taken,valid,c,if_neg z]
    rw [eq] at j
    have index : c.regs.rcx = BitVec.ofNat 64 i := by
      change t.regs.rcx-1 = _
      rw [h.index,BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    obtain ⟨v,path,done⟩ := ih (t:=c) ⟨rfl,h.live,h.forward,h.sp,clean,index,h.answer⟩ (by omega)
    exact ⟨v,(p.trans (q.trans j)).trans path,done⟩

def endLog (base sp : Val) : List Event :=
  [⟨base+190,5,[]⟩,⟨base+195,2,[]⟩] ++ popLog base sp

theorem exitPath (e : Entry os base s) (h : Clearing base s t 0) :
    ∃ v, Path base t (endLog base s.regs.rsp) v ∧ v.ms = none ∧
      v.rip = returnPC s ∧ v.regs.rsp = s.regs.rsp + 8 ∧
      v.regs.rax = status (pointers base s) (count s) s.mem.read ∧
      nonvolatile v = nonvolatile s ∧ v.flags.df = false ∧
      Outside (bottom s) 2000 s.mem.read v.mem.read := by
  have pc : t.rip = base+190 := h.pc
  have p := single190 (s:=t) (h.clean.stable.code e) pc h.live
  let a := op190 t
  have pa : a.rip = base+195 := by change t.rip+5 = _;rw [pc,BitVec.add_assoc];rfl
  have q := single195 (s:=a) (h.clean.stable.code e) pa h.live
  have next : a.rip+2#64+5 = base+202 := by rw [pa,BitVec.add_assoc,BitVec.add_assoc];rfl
  have valid : canonical (base+202) = true := e.codeValid 202 (by decide)
  let b := {a with rip := base+202}
  have eq : op195 a = b := by simp only [op195,Cpu.setRipChecked,next,valid,if_true];rfl
  rw [eq] at q
  have back : Back base s b := ⟨rfl,h.live,h.sp,h.clean.stable⟩
  obtain ⟨v,last,mem,sp',pc',live,nv,rax,df⟩ := restorePath e back
  refine ⟨v,(p.trans q).trans last,live,pc',sp',rax.trans h.answer,nv,df.trans h.forward,?_⟩
  rw [mem]
  exact h.clean.frame

end Quic.OnFin.X86_64
