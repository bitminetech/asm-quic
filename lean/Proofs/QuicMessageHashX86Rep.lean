import X86.Theorems
import Proofs.QuicMessageHashX86Setup

namespace Quic.MessageHash.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {link : LinkProfile} {base : Val} {s t u : Cpu} {a : Val}

theorem dec119 : decode ((x86Image.drop 119).take (width 119)) = some ⟨.repstrop .rep .movs .b, 2⟩ := by
  rw [show ((x86Image.drop 119).take (width 119)) = [0xf3,0xa4] by decide +kernel]
  rfl

def moveByte : Instr := ⟨.repstrop .rep .movs .b, 2⟩

theorem repeatStep (s : Cpu) (live : s.ms = none) (df : s.flags.df = false)
    (nonzero : s.regs.rcx ≠ 0) :
    step moveByte s = { s with
      regs := { s.regs with rcx := s.regs.rcx - 1, rsi := s.regs.rsi + 1, rdi := s.regs.rdi + 1 }
      mem := s.mem.write s.regs.rdi (s.mem.read s.regs.rsi) } := by
  have applies : repApplies .rep .movs = true := by decide
  have nz : s.regs.rcx ≠ 0#64 := nonzero
  simp [moveByte, step, Cpu.stopped, live, df, nz, beq_iff_eq, Op.lockIllegal,
    applies, RepPrefix.terminates, stringIter, Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setReg,
    Regs.get, Regs.set, Value.writeView, Size.bytes,
    Mem.readSize, Mem.readN, Mem.writeSize, Mem.writeN]

theorem emptyStep (s : Cpu) (live : s.ms = none) (zero : s.regs.rcx = 0) :
    step moveByte s = { s with rip := s.rip + 2 } := by
  apply step_repstrop_rcx_zero
  · exact live
  · rfl
  · exact zero



def byteEvent (base a : Val) (n : Nat) : Event :=
  ⟨base+119,2,[(.read,offset a (616+n),1),(.write,offset a (732+n),1)]⟩

theorem repNext (e : Entry link base s) (r : Resumed base s u) {n : Nat}
    (h : Moving base s u t n) (fit : n < 32) :
    ∃ v, Path base t [byteEvent base (tls s) n] v ∧ Moving base s u v (n+1) := by
  have code := imageDuring (t:=t) e r h.copied (by omega)
  have nz : t.regs.rcx ≠ 0 := by
    rw [h.left]
    intro eq
    have l := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at l
    change 32-n=0 at l
    omega
  have path := one (off:=119) code (by decide +kernel) h.pc h.live dec119 (repeatStep t h.live h.df nz)
  unfold observe at path
  simp only [h.pc,if_neg nz,h.src,h.dst] at path
  refine ⟨_,path,rfl,h.live,h.bp,h.sp,h.df,?_,?_,?_,?_⟩
  · exact (addOffset (tls s) (616+n) 1).trans (congrArg (offset (tls s)) (Nat.add_assoc _ _ _))
  · exact (addOffset (tls s) (732+n) 1).trans (congrArg (offset (tls s)) (Nat.add_assoc _ _ _))
  · have m : 32-n = (32-(n+1))+1 := by omega
    rw [h.left,m,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ (BitVec.ofNat 64 1)
  · rw [← Nat.add_assoc]
    apply h.copied.copy (n:=1) (by omega)
    · intro p sep
      rw [byteRead,if_neg (show p ≠ offset (tls s) (732+n) from fun eq => sep ⟨0,by decide,eq⟩)]
    · intro i hi
      obtain rfl : i = 0 := by omega
      simp

theorem repPath (e : Entry link base s) (r : Resumed base s u) (h : Moving base s u t 0)
    (n : Nat) (fit : n ≤ 32) :
    ∃ v, Path base t ((List.range n).map (byteEvent base (tls s))) v ∧ Moving base s u v n := by
  induction n with
  | zero => exact ⟨t,.done _,h⟩
  | succ n ih =>
    obtain ⟨mid,p,h'⟩ := ih (by omega)
    obtain ⟨v,q,last⟩ := repNext e r h' fit
    rw [List.range_succ,List.map_append]
    exact ⟨v,p.trans q,last⟩

theorem repDone (e : Entry link base s) (r : Resumed base s u) (h : Moving base s u t 32) :
    Path base t [⟨base+119,2,[]⟩] { t with rip := base+121 } := by
  have code := imageDuring (t:=t) e r h.copied (by decide)
  have p := one (off:=119) code (by decide +kernel) h.pc h.live dec119 (emptyStep t h.live h.left)
  have zero : t.regs.rcx = 0 := h.left
  unfold observe at p
  simp only [h.pc,if_pos zero,BitVec.add_assoc] at p
  exact p

#print axioms repPath
end Quic.MessageHash.X86_64
