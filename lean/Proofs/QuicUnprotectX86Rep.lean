import Proofs.QuicUnprotectX86Copied
import X86.Theorems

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


def moveByte : Instr := ⟨.repstrop .rep .movs .b,2⟩

private theorem repeatStep (s : Cpu) (live : s.ms = none) (df : s.flags.df = false)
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

private theorem emptyStep (s : Cpu) (live : s.ms = none) (zero : s.regs.rcx = 0) :
    step moveByte s = { s with rip := s.rip+2 } := by
  apply step_repstrop_rcx_zero
  · exact live
  · rfl
  · exact zero


def repLog (base : Val) (s : Cpu) (i : Nat) : Nat → List Event
  | 0 => [⟨base+130,2,[]⟩]
  | k+1 => ⟨base+130,2,[(.read,atByte (pointers s).source i,1),
      (.write,atByte (pointers s).hp.sample i,1)]⟩ :: repLog base s (i+1) k

structure Moving (base : Val) (s t : Cpu) (i k : Nat) : Prop where
  pc : t.rip = base+130
  live : t.ms = none
  df : t.flags.df = false
  sp : t.regs.rsp = spot s 1624
  key : t.regs.rbx = s.regs.rdi
  buf : t.regs.rbp = s.regs.rsi
  pn : t.regs.r12 = s.regs.rdx
  dst : t.regs.rdi = atByte (pointers s).hp.sample i
  src : t.regs.rsi = atByte (pointers s).source i
  len : t.regs.rcx = BitVec.ofNat 64 k

theorem repPath (e : Entry os base s) (f : Fixed s m) (work : m.readSize .q (spot s 1632) = s.regs.r8)
    (fit : (pointers s).fits) (h : Moving base s t i k) (sum : i+k = 16)
    (out : Quic.Copy.Copied m.read t.mem.read (pointers s).hp.sample (pointers s).source i) :
    ∃ u, Path base t (repLog base s i k) u ∧ u.rip = base+132 ∧ Retained s u := by
  induction k generalizing i t with
  | zero =>
    have eq : i = 16 := by omega
    subst i
    obtain ⟨stable,slot⟩ := Fixed.after e f out (by decide)
    have z : t.regs.rcx = 0 := h.len
    have p := one (off:=130) (stable.code e) (by decide +kernel) h.pc h.live (dec130 (win os))
      (emptyStep t h.live z)
    simp only [observe,h.pc,z,if_true] at p
    refine ⟨_,p,?_,h.live,h.df,h.sp,h.key,h.buf,h.pn,slot.trans work,stable,
      e.buffers.transfer fit (fun _ off => f.same e off) out⟩
    change base+130+2 = _
    rw [BitVec.add_assoc];rfl
  | succ left ih =>
    have stable := (Fixed.after e f out (by omega)).1
    have nz : t.regs.rcx ≠ 0 := by
      rw [h.len,ne_eq,←BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      change left+1 ≠ 0
      omega
    let next : Cpu := { t with
      regs := { t.regs with rcx := t.regs.rcx - 1, rsi := t.regs.rsi + 1, rdi := t.regs.rdi + 1 }
      mem := t.mem.write t.regs.rdi (t.mem.read t.regs.rsi) }
    have p := one (off:=130) (stable.code e) (by decide +kernel) h.pc h.live (dec130 (win os))
      (repeatStep t h.live h.df nz)
    have nxt : Moving base s next (i+1) left := by
      refine ⟨h.pc,h.live,h.df,h.sp,h.key,h.buf,h.pn,?_,?_,?_⟩
      · change t.regs.rdi+1 = _
        rw [h.dst];exact plus _ i 1
      · change t.regs.rsi+1 = _
        rw [h.src];exact plus _ i 1
      · change t.regs.rcx-1 = _
        rw [h.len,BitVec.ofNat_add];bv_omega
    have data : Quic.Copy.Copied m.read next.mem.read (pointers s).hp.sample (pointers s).source (i+1) := by
      apply Quic.Copy.extend e.buffers.dst.bound (e.buffers.source fit).bound
        (.inr (e.buffers.separate fit)) out (by omega)
      · intro j hj
        have eq : j = 0 := by omega
        subst j
        simp [next,h.dst,h.src,atByte,Quic.Copy.address]
      · intro a away
        simp only [next,h.dst]
        exact Mem.read_write_ne _ _ _ _ (away 0 (by decide))
    obtain ⟨u,tail,done⟩ := ih nxt (by omega) data
    refine ⟨u,?_,done⟩
    have both := p.trans tail
    simpa only [observe,h.pc,if_neg nz,h.src,h.dst,List.cons_append,List.nil_append,repLog] using both

end Quic.Unprotect.X86_64
