import Proofs.QuicHkdfExtractX86Leaf
import Proofs.QuicKeyUpdateX86ExpandCall
import Proofs.QuicKeyUpdateX86Children
namespace Quic.KeyUpdate.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.KeyUpdate.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {base : Val} {s t u v : Cpu} {a : Val} {os : OS}

variable {x y : Cpu} {d : Side} {ra : Nat}


open Quic.Copy.X86_64 (Executes expectedTrace)
open Quic.HkdfExtract (inside)
open Quic.ExpandLabel (collect_eq)
variable {i k : Nat} {src : Val}

structure CopyArgs (base : Val) (s t : Cpu) (src : Val) (i k ra : Nat) :
    Prop extends Prepared base s t ra where
  pc : t.rip = copyPC base
  fromAddr : t.regs.rsi = src
  dest : t.regs.rdi = field (pointers base s) i
  ptr : t.regs.rdx = work s+64
  length : t.mem.readSize .q (work s+64) = BitVec.ofNat 64 k

structure Transfer (base : Val) (s : Cpu) (src : Val) (i k : Nat) : Prop where
  range : i+k ≤ 2024
  size : k = 32 ∨ k = 48
  write : Allowed i k
  source : src.toNat+k ≤ 2^64
  separate : Quic.Copy.Separated (field (pointers base s) i) src k
  aligned : Quic.SendVN.alignedPair (field (pointers base s) i) src

def copyLog (base : Val) (s : Cpu) (src : Val) (i k : Nat) :=
  expectedTrace (copyPC base) (field (pointers base s) i) src (work s+64) (inner s) k

structure AfterCopy (base : Val) (s t u : Cpu) (src : Val) (i k ra : Nat) :
    Prop extends Resident base s u where
  pc : u.rip = offset base ra
  sp : u.regs.rsp = work s
  record : Copied (bottom s) 1856 (pointers base s) src i k t.mem.read u.mem.read
  space : u.regs.r12 = t.regs.r12
  index : u.regs.r13 = t.regs.r13

theorem header (s : Cpu) : work s+64 = spillAddress s 9 := by unfold work spillAddress; bv_omega

theorem CopyArgs.entry (h : CopyArgs base s t src i k ra) (e : Entry base s)
    (g : Transfer base s src i k) :
    ∃ entry : Quic.Copy.X86_64.Entry (copyPC base) t, entry.count = k := by
  have sz := g.size
  have pos : 0 < k := by omega
  have span := e.inputs.span g.range pos
  have room := e.stackLower
  have avoid {n : Nat} (hn : n ≤ 18) (a) (hit : Quic.Copy.Inside (field (pointers base s) i) k a)
      (j) (hj : j < 8) : a ≠ Quic.Copy.address (spillAddress s n) j := by
    intro eq
    apply span.apart a hit
    rw [eq]
    unfold within
    change _ ≤ (spillAddress s n + BitVec.ofNat 64 j).toNat ∧
      (spillAddress s n + BitVec.ofNat 64 j).toNat < _
    rw [slotByte e hn hj,bottomNat e]
    omega
  refine ⟨⟨h.pc,h.live,h.df,?_,k,?_,by omega,?_,?_,?_,?_,?_,?_,?_,?_,h.valid e⟩,rfl⟩
  · intro j hj
    have f := e.copySeparate j hj
    exact (h.frame _ ((off e).mp f.1) f.2.1).trans (e.copyLoaded j hj)
  · rw [h.ptr];exact h.length
  · rw [h.fromAddr];exact g.source
  · rw [h.dest];exact span.bound
  · rw [h.dest,h.fromAddr];exact g.separate
  · rw [h.dest]
    intro a hit j hj eq
    subst a
    exact (e.copySeparate j hj).2.1 (e.inputs.allow g.write pos hit)
  · rw [h.dest,h.sp];exact avoid (by decide)
  · rw [h.dest,h.ptr,header];exact avoid (by decide)
  · rw [h.room e];have := e.stackAlign;omega
  · rw [h.dest,h.fromAddr,h.ptr,header,slotNat e (by decide)]
    exact ⟨g.aligned.1,g.aligned.2,by have := e.stackAlign;omega⟩

theorem copyCall (e : Entry base s) (h : CopyArgs base s t src i k ra)
    (g : Transfer base s src i k) :
    ∃ u, Executes (copyPC base) (copyLog base s src i k) t u ∧ AfterCopy base s t u src i k ra := by
  obtain ⟨entry,eq⟩ := h.entry e g
  obtain ⟨u,run,pc,live,regs,same,data⟩ := Quic.Copy.X86_64.call _ _ entry
  rw [h.dest,h.fromAddr,h.ptr,h.sp,eq] at run
  rw [h.dest,h.fromAddr,eq] at data
  have sz := g.size
  have pos : 0 < k := by omega
  have fit := (e.inputs.span g.range pos).bound
  have changed (a) (off : ¬within (field (pointers base s) i) k a) : u.mem.read a = t.mem.read a := by
    rw [data,if_neg (show ¬Quic.Copy.Inside _ _ _ from off)]
  have nv : nonvolatile u = nonvolatile t := by unfold nonvolatile;rw [regs]
  have r := h.resume e live pc (by rw [regs]) nv ((congrArg (fun z => z.1.df) same).trans h.df)
    (fun a _ w => changed a (fun bad => w (e.inputs.allow g.write pos bad)))
  refine ⟨u,run,r.1,r.2.1,r.2.2,⟨?_,fun a _ => changed a⟩,by rw [regs],by rw [regs]⟩
  apply collect_eq
  intro j hj
  rw [data,if_pos (show Quic.Copy.Inside _ _ _ from inside fit hj)]
  rw [Quic.DeriveKeys.pos fit hj,Nat.add_sub_cancel_left]
  rfl

theorem copyLength (base : Val) (s : Cpu) (src : Val) (i k : Nat) :
    (copyLog base s src i k).length = k+4 := by
  simp [copyLog,expectedTrace,Quic.Copy.X86_64.transfers]
  <;> omega

end Quic.KeyUpdate.X86_64
