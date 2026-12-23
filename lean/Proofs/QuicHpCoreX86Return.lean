import Proofs.QuicHpCoreX86Ready

namespace Quic.HpCore.X86_64
open X86 Crypto.X86_64
open Quic.HpMask (zeroInput)
open Quic.TlsHash.X86_64 (offset_nat outside)
open Quic.HkdfExtract (atByte within)
open Crypto.AES128CTR.X86_64
open Crypto.Baseline (Authority)

set_option maxRecDepth 18000
set_option maxHeartbeats 2500000
variable {os : OS} {base : Val} {s t u : Cpu} {a : Authority}
variable {c : WrapperInvocation (childPC os base)}

structure Returned (base : Val) (s u : Cpu) : Prop where
  pc : u.rip = base + 112
  sp : u.regs.rsp = staging s
  live : u.ms = none
  df : u.flags.df = false
  status : u.regs.rax = 0
  dst : u.regs.rbp = s.regs.rdx
  stable : Stable s u.mem
  output : ∀ i : Fin 16, u.mem.read (atByte (staging s + 96) i.val) =
    (expected (pointers s) s.mem.read)[i].toBitVec

theorem survive (e : Entry os base s) (h : Issued os base s t) (eq : c.cpu = t)
    (eff : ChildResult c u) : Stable s u.mem := by
  intro x hx
  have keep := h.fixed.stable x hx
  rw [← eq] at keep
  refine (eff.frame x ?_ ?_).trans keep
  all_goals
    have lo := e.stackLower
    have hi := e.stackUpper
    unfold free stackFree outside at hx
  · have low : (wrapperAllocation c.cpu).base = bottom s := by
      rw [eq]
      change t.regs.rsp - 48 - 712 - 664 = _
      rw [h.sp]
      unfold spot atByte;bv_omega
    rw [Crypto.Baseline.Region.Contains,low,e.low]
    change ¬(_ ∧ x.toNat < s.regs.rsp.toNat-1616+1432)
    omega
  · have addr : c.cpu.regs.get .rcx + 8#64 = atByte (bottom s) 1512 := by
      rw [eq]
      change t.regs.rcx + 8 = _
      rw [h.output]
      unfold staging atByte bottom;bv_omega
    have loc : (atByte (bottom s) 1512).toNat = s.regs.rsp.toNat-1616+1512 := by
      rw [atByte,offset_nat _ _ (by rw [e.low];omega),e.low]
    change ¬ within (c.cpu.regs.get .rcx + 8#64) 32 x
    rw [addr,within,loc]
    omega

theorem returned (e : Entry os base s) (h : Issued os base s t) (eq : c.cpu = t)
    (k : c.key = read16 s.mem.read s.regs.rdi) (b : c.counter = read16 s.mem.read s.regs.rsi)
    (eff : ChildResult c u) : Returned base s u := by
  have rsp : c.cpu.regs.get .rsp = spot s 1424 := eq ▸ h.sp
  have slot : spot s 1424 + 8#64 = staging s := by unfold spot atByte bottom staging;bv_omega
  have saved : u.regs.rbp = c.cpu.regs.rbp := eff.abi.saved ⟨1,by decide⟩
  have df : u.flags.df = c.cpu.flags.df := congrArg (fun z => z.2.2.2.2.2) eff.platform
  refine ⟨eff.abi.returns.trans ?_,eff.abi.stack.trans ((congrArg (· + 8#64) rsp).trans slot),
    eff.abi.live,df.trans ?_,eff.status,saved.trans ?_,survive e h eq eff,?_⟩
  · rw [eq];exact h.ret
  · rw [eq];exact h.df
  · rw [eq];exact h.mask
  · intro i
    have addr : c.cpu.regs.get .rcx + 24#64 = staging s + 96 := by
      rw [eq]
      change t.regs.rcx + 24 = _
      rw [h.output,BitVec.add_assoc];rfl
    have byte := eff.bytes i
    rw [addr,k,b] at byte
    exact byte

theorem Issued.invoke (h : Issued os base s t) (e : Entry os base s) (g : Grants os base s a) :
    ∃ (c : WrapperInvocation (childPC os base)) (u : Cpu), c.cpu = t ∧
      c.input = zeroInput ∧ CtrNativeRun (childPC os base) a t (wrapperEvents c) u ∧
      (wrapperEvents c).length ≤ c.bound ∧ Returned base s u := by
  obtain ⟨c,eq,auth,z,cap,k,b⟩ := h.ready e g
  obtain ⟨u,run,len,eff⟩ := child c z cap
  rw [eq,auth] at run
  exact ⟨c,u,eq,z,run,len,returned e h eq k b eff⟩

#print axioms Issued.invoke

end Quic.HpCore.X86_64
