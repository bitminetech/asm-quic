import Proofs.QuicExpandLabelX86Move
import Proofs.QuicMessageHashX86Rep

namespace Quic.ExpandLabel.X86_64
open Quic.HkdfExtract
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.ExpandLabel.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

variable {dst : Val} {pc : Nat}

open Quic.MessageHash.X86_64 (repeatStep emptyStep moveByte)

def moveLog (base src dst : Val) (pc i : Nat) : Event :=
  ⟨atByte base pc,2,[(.read,atByte src i,1),(.write,atByte dst i,1)]⟩

structure Moving (base : Val) (s t u : Cpu) (pc : Nat) (src dst : Val) (n i : Nat) : Prop where
  site : After base s t u pc
  srcReg : u.regs.rsi = atByte src i
  dstReg : u.regs.rdi = atByte dst i
  left : u.regs.rcx = BitVec.ofNat 64 (n-i)
  same : ∀ a, ¬ within dst n a → u.mem.read a = t.mem.read a
  part : ∀ j < i, u.mem.read (atByte dst j) = t.mem.read (atByte src j)

def RepSite (pc : Nat) := pc = 228 ∨ pc = 315 ∨ pc = 507

theorem moveSite (os : OS) (site : RepSite pc) :
    pc ∈ x86Sites ∧ decode (((x86Image (win os)).drop pc).take (width pc)) = some moveByte := by
  rcases site with rfl|rfl|rfl
  · exact ⟨by decide +kernel,dec228 (win os)⟩
  · exact ⟨by decide +kernel,dec315 (win os)⟩
  · exact ⟨by decide +kernel,dec507 (win os)⟩

theorem moveOne (e : Entry os base s) (site : RepSite pc) (g : Route s src dst n)
    (h : Moving base s t u pc src dst n i) (fit : i < n) :
    ∃ v, Path base u [moveLog base src dst pc i] v ∧
      Moving base s t v pc src dst n (i+1) := by
  have r := h.site
  have small := g.bound
  have nz : u.regs.rcx ≠ 0 := by
    rw [h.left]
    intro eq
    have z := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at z
    change n-i=0 at z
    omega
  obtain ⟨atPC,decoder⟩ := moveSite os site
  have path := one (r.stable.code e) atPC r.pcEq r.live decoder (repeatStep u r.live r.df nz)
  have log : observe u moveByte = moveLog base src dst pc i := by
    unfold observe moveByte
    simp only [r.pcEq,if_neg nz,h.srcReg,h.dstReg]
    rfl
  rw [log] at path
  have same := h.same (atByte src i) fun hit => g.apart _ hit (inside g.source fit)
  let mem := u.mem.write u.regs.rdi (u.mem.read u.regs.rsi)
  have effect : ∀ a, ¬ within dst n a → mem.read a = u.mem.read a := by
    intro a off
    apply Mem.read_write_ne
    rw [h.dstReg]
    intro eq
    exact off (eq.symm ▸ inside g.dest fit)
  have stable : Stable s mem := fun a ha =>
    (effect a fun hit => g.safe a hit ha).trans (r.stable a ha)
  refine ⟨_,path,⟨r.pcEq,r.live,r.df,r.sp,r.context,stable⟩,
    ?_,?_,?_,fun a ha => (effect a ha).trans (h.same a ha),?_⟩
  · change u.regs.rsi+1 = _
    rw [h.srcReg];exact plus _ _ 1
  · change u.regs.rdi+1 = _
    rw [h.dstReg];exact plus _ _ 1
  · change u.regs.rcx-1 = _
    rw [h.left,show n-i = n-(i+1)+1 by omega,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ (BitVec.ofNat 64 1)
  · intro j hj
    change mem.read _ = _
    unfold mem
    rw [h.srcReg,h.dstReg,same]
    by_cases eq : j = i
    · subst j;rw [Mem.read_write_same]
    · rw [Mem.read_write_ne,h.part j (by omega)]
      intro clash
      have z := congrArg BitVec.toNat clash
      have bound := g.dest
      simp only [atByte,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show j < 2^64 by omega),
        Nat.mod_eq_of_lt (show i < 2^64 by omega)] at z
      rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at z
      omega

theorem movePrefix (e : Entry os base s) (site : RepSite pc) (g : Route s src dst n)
    (h : Moving base s t t pc src dst n 0) (fit : i ≤ n) :
    ∃ v, Path base t ((List.range i).map (moveLog base src dst pc)) v ∧
      Moving base s t v pc src dst n i := by
  induction i with
  | zero => exact ⟨t,.done _,h⟩
  | succ i ih =>
    obtain ⟨mid,p,next⟩ := ih (by omega)
    obtain ⟨v,q,last⟩ := moveOne e site g next fit
    rw [List.range_succ,List.map_append]
    exact ⟨v,p.trans q,last⟩

def repLog (base src dst : Val) (pc n : Nat) :=
  (List.range n).map (moveLog base src dst pc) ++ [⟨atByte base pc,2,[]⟩]

theorem moveAll (e : Entry os base s) (site : RepSite pc) (g : Route s src dst n)
    (r : At base s t pc) (source : t.regs.rsi = src) (dest : t.regs.rdi = dst)
    (amt : t.regs.rcx = BitVec.ofNat 64 n) :
    ∃ u, Path base t (repLog base src dst pc n) u ∧
      After base s t u (pc+2) ∧ Changed t.mem u.mem src dst n ∧ u.regs.rdi = atByte dst n := by
  have h : Moving base s t t pc src dst n 0 :=
    ⟨⟨r.pc,r.live,r.df,r.sp,rfl,r.fixed.stable e⟩,by simpa [atByte] using source,
      by simpa [atByte] using dest,amt,fun _ _ => rfl,by simp⟩
  obtain ⟨mid,p,f⟩ := movePrefix e site g h (Nat.le_refl n)
  have q := f.site
  have zero : mid.regs.rcx = 0 := by rw [f.left,Nat.sub_self];rfl
  obtain ⟨atPC,decoder⟩ := moveSite os site
  have path := one (q.stable.code e) atPC q.pcEq q.live decoder (emptyStep mid q.live zero)
  have log : observe mid moveByte = ⟨atByte base pc,2,[]⟩ := by
    unfold observe moveByte
    simp only [q.pcEq,if_pos zero]
  rw [log] at path
  refine ⟨_,p.trans path,⟨?_,q.live,q.df,q.sp,q.context,q.stable⟩,⟨f.same,f.part⟩,f.dstReg⟩
  change mid.rip+2 = _
  rw [q.pcEq];exact plus _ _ 2

#print axioms moveAll
end Quic.ExpandLabel.X86_64
