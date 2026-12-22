import Proofs.QuicHkdfExtractX86Leaf
import Proofs.QuicMessageHashX86Rep

namespace Quic.HkdfExtract.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.HkdfExtract.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

open Quic.MessageHash.X86_64 (repeatStep emptyStep moveByte)
variable {pc : Nat}

def moveLog (base src dst : Val) (pc i : Nat) : Event :=
  ⟨atByte base pc,2,[(.read,atByte src i,1),(.write,atByte dst i,1)]⟩

structure Moving (base : Val) (s t : Cpu) (m : Mem) (pc : Nat) (src : Val) (k i : Nat) : Prop where
  atSite : At base s t pc
  srcReg : t.regs.rsi = atByte src i
  dstReg : t.regs.rdi = atByte (spot s k) i
  left : t.regs.rcx = BitVec.ofNat 64 (32-i)
  same : Delta (bottom s) k 32 m.read t.mem.read
  part : ∀ j < i, t.mem.read (atByte (spot s k) j) = s.mem.read (atByte src j)

theorem moveSite (os : OS) (site : pc = 222 ∨ pc = 310) :
    pc ∈ x86Sites ∧ decode (((x86Image (win os)).drop pc).take (width pc)) = some moveByte := by
  rcases site with rfl|rfl
  · exact ⟨by decide +kernel,dec222 (win os)⟩
  · exact ⟨by decide +kernel,dec310 (win os)⟩

theorem moveOne (e : Entry os base s) (site : pc = 222 ∨ pc = 310)
    (g : Source (bottom s) 1232 src) (ne : src ≠ 0) (bound : k+32 ≤ 992)
    (h : Moving base s t m pc src k i) (fit : i < 32) :
    ∃ v, Path base t [moveLog base src (spot s k) pc i] v ∧
      Moving base s v m pc src k (i+1) := by
  have r := h.atSite
  have nz : t.regs.rcx ≠ 0 := by
    rw [h.left]
    intro eq
    have z := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at z
    change 32-i=0 at z
    omega
  obtain ⟨atPC,decoder⟩ := moveSite os site
  have path := one (r.fixed.code e) atPC r.pc r.live decoder (repeatStep t r.live r.df nz)
  have log : observe t moveByte = moveLog base src (spot s k) pc i := by
    unfold observe moveByte
    simp only [r.pc,if_neg nz,h.srcReg,h.dstReg]
    rfl
  rw [log] at path
  have same := r.fixed.source e g ne fit
  let mem := t.mem.write t.regs.rdi (t.mem.read t.regs.rsi)
  have effect : Delta (bottom s) k 32 t.mem.read mem.read := by
    intro a off
    apply Mem.read_write_ne
    rw [h.dstReg]
    intro eq
    exact off (eq.symm ▸ inside (e.area.stack.segment (i:=k) (by omega) (by omega)) fit)
  refine ⟨_,path,⟨r.pc,r.live,r.df,r.sp,r.salt,r.ikm,r.dst,r.fixed.next e effect (by omega)⟩,
    ?_,?_,?_,h.same.trans effect,?_⟩
  · change t.regs.rsi+1 = _
    rw [h.srcReg];exact plus _ _ 1
  · change t.regs.rdi+1 = _
    rw [h.dstReg];exact plus _ _ 1
  · change t.regs.rcx-1 = _
    rw [h.left,show 32-i = 32-(i+1)+1 by omega,BitVec.ofNat_add]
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
      unfold spot at z
      rw [plus,plus,e.area.stack.index (by omega),e.area.stack.index (by omega)] at z
      omega

theorem movePrefix (e : Entry os base s) (site : pc = 222 ∨ pc = 310)
    (g : Source (bottom s) 1232 src) (ne : src ≠ 0) (bound : k+32 ≤ 992)
    (h : Moving base s t m pc src k 0) (fit : i ≤ 32) :
    ∃ v, Path base t ((List.range i).map (moveLog base src (spot s k) pc)) v ∧
      Moving base s v m pc src k i := by
  induction i with
  | zero => exact ⟨t,.done _,h⟩
  | succ i ih =>
    obtain ⟨mid,p,next⟩ := ih (by omega)
    obtain ⟨v,q,last⟩ := moveOne e site g ne bound next fit
    rw [List.range_succ,List.map_append]
    exact ⟨v,p.trans q,last⟩

def repLog (base src dst : Val) (pc : Nat) :=
  (List.range 32).map (moveLog base src dst pc) ++ [⟨atByte base pc,2,[]⟩]

theorem moveAll (e : Entry os base s) (site : pc = 222 ∨ pc = 310)
    (g : Source (bottom s) 1232 src) (ne : src ≠ 0) (bound : k+32 ≤ 992)
    (r : At base s t pc) (source : t.regs.rsi = src) (dest : t.regs.rdi = spot s k)
    (amt : t.regs.rcx = 32) :
    ∃ u, Path base t (repLog base src (spot s k) pc) u ∧
      At base s u (pc+2) ∧ Delta (bottom s) k 32 t.mem.read u.mem.read ∧
      Filled s.mem.read u.mem.read src (spot s k) := by
  have h : Moving base s t t.mem pc src k 0 :=
    ⟨r,by simpa [atByte] using source,by simpa [atByte] using dest,amt,Delta.refl,by simp⟩
  obtain ⟨mid,p,f⟩ := movePrefix e site g ne bound h (Nat.le_refl 32)
  have q := f.atSite
  have zero : mid.regs.rcx = 0 := by rw [f.left,Nat.sub_self];rfl
  obtain ⟨atPC,decoder⟩ := moveSite os site
  have path := one (q.fixed.code e) atPC q.pc q.live decoder (emptyStep mid q.live zero)
  have log : observe mid moveByte = ⟨atByte base pc,2,[]⟩ := by
    unfold observe moveByte
    simp only [q.pc,if_pos zero]
  rw [log] at path
  refine ⟨_,p.trans path,⟨?_,q.live,q.df,q.sp,q.salt,q.ikm,q.dst,q.fixed⟩,f.same,Filled.copy ne f.part⟩
  change mid.rip+2 = _
  rw [q.pc];exact plus _ _ 2

#print axioms moveAll
end Quic.HkdfExtract.X86_64
