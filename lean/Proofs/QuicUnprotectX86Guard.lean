import Proofs.QuicUnprotectX86Test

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


structure Checked (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base+58
  live : t.ms = none
  df : t.flags.df = false
  sp : t.regs.rsp = s.regs.rsp-104
  key : t.regs.rbx = s.regs.rdi
  buf : t.regs.rbp = s.regs.rsi
  pn : t.regs.r12 = s.regs.rdx
  work : t.mem.readSize .q (spot s 1632) = s.regs.r8
  fixed : Fixed s t.mem

def Reject (base : Val) (s t : Cpu) :=
  Back base s t ∧ t.regs.rax = 3 ∧ t.flags.df = false ∧ Fixed s t.mem

local instance (p : Args) : Decidable p.fits := by unfold Args.fits; infer_instance

def guardLog (base : Val) (s : Cpu) :=
  [(⟨base+43,6,[]⟩ : Event)] ++
    if s.regs.rcx.toNat < 20 then [] else [⟨base+49,3,[]⟩,⟨base+52,6,[]⟩]

theorem guardPath (e : Entry os base s) (h : Tested base s t) :
    ∃ u, Path base t (guardLog base s) u ∧
      (if (pointers s).fits then Checked base s u else Reject base s u) := by
  have code := h.fixed.code e
  have p := single43 (s:=t) code h.pc h.live
  have can : canonical (base+283) = true := e.codeValid 283 (by decide)
  unfold guardLog
  rw [op43,h.short] at p
  by_cases short : s.regs.rcx.toNat < 20
  · have no : ¬s.regs.rdx.toNat + 20 ≤ s.regs.rcx.toNat := by omega
    simp only [short,decide_true,if_true,h.pc,BitVec.add_assoc] at p
    change Path base t _ (t.setRipChecked (base+283)) at p
    simp only [Cpu.setRipChecked,can,if_true] at p
    simp only [if_pos short,if_neg (show ¬(pointers s).fits from no)]
    exact ⟨_,p,⟨rfl,h.live,h.sp,h.fixed.stable e⟩,h.status,h.df,h.fixed⟩
  rw [if_neg short]
  simp only [short,decide_false,Bool.false_eq_true,if_false,h.pc,BitVec.add_assoc] at p
  let v := {t with rip := base+49}
  have m := single49 (s:=v) code rfl h.live
  let z := op49 v
  have pc : z.rip = base+52 := by change base+49+3 = _;rw [BitVec.add_assoc];rfl
  have q := single52 (s:=z) code pc h.live
  have bad : Cc.a.eval z.flags = decide (¬s.regs.rdx.toNat + 20 ≤ s.regs.rcx.toNat) := by
    change Cc.a.eval (Flags.sub .q t.regs.r12 t.regs.rcx t.flags) = _
    rw [above,h.pn,h.room,BitVec.toNat_sub_of_le (show (20 : Val).toNat ≤ _ from Nat.le_of_not_lt short)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,show (20 : Val).toNat = 20 by decide];omega
  rw [op52,bad] at q
  have direction : z.flags.df = false := h.df
  by_cases fit : s.regs.rdx.toNat+20 ≤ s.regs.rcx.toNat
  · simp only [if_pos (show (pointers s).fits from fit)]
    simp only [fit,not_true_eq_false,decide_false,Bool.false_eq_true,if_false,pc,BitVec.add_assoc] at q
    exact ⟨_,p.trans (m.trans q),rfl,h.live,direction,h.sp,h.key,h.buf,h.pn,h.work,h.fixed⟩
  · simp only [if_neg (show ¬(pointers s).fits from fit)]
    simp only [fit,not_false_eq_true,decide_true,if_true,pc,BitVec.add_assoc] at q
    change Path base z _ (z.setRipChecked (base+283)) at q
    simp only [Cpu.setRipChecked,can,if_true] at q
    exact ⟨_,p.trans (m.trans q),⟨rfl,h.live,h.sp,h.fixed.stable e⟩,h.status,direction,h.fixed⟩

end Quic.Unprotect.X86_64
