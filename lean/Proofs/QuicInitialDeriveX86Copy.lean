import Proofs.QuicInitialDeriveX86Init
import Proofs.QuicCopyX86_64

namespace Quic.InitialDerive.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InitialDerive.Registered
open Quic.HkdfExtract (atByte within Delta inside plus)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}


open Quic.ExpandLabel (Span)

structure CopyCode (base : Val) (s : Cpu) : Prop where
  loaded : Quic.Copy.X86_64.HasImage (copyPC base) s.mem
  separate : ∀ i < 11, stackFree s (atByte (copyPC base) i)
  target : canonical (copyPC base) = true

structure ForCopy (base : Val) (s t : Cpu) (src : Val) (k n ret : Nat) : Prop where
  pc : t.rip = copyPC base
  live : t.ms = none
  df : t.flags.df = false
  sp : t.regs.rsp = spot s 1528
  size : t.regs.r12 = s.mem.readSize .q s.regs.rsi
  dst : t.regs.rbp = s.regs.rdi
  cid : t.regs.rbx = s.regs.rsi
  fixed : Fixed s t.mem
  fromAddr : t.regs.rsi = src
  dest : t.regs.rdi = spot s k
  ptr : t.regs.rdx = spot s 1856
  amount : t.mem.readSize .q (spot s 1856) = BitVec.ofNat 64 n
  saved : t.mem.readSize .q (spot s 1528) = atByte base ret

theorem ForCopy.entry (h : ForCopy base s t src k n ret) (e : Entry os base s) (r : CopyCode base s)
    (span : Span (bottom s) 1936 src n) (al : src.toNat%8 = 0)
    (lo : 1592 ≤ k) (hi : k+n ≤ 1664) (aligned : k%8 = 0) (resume : ret < 429) :
    ∃ entry : Quic.Copy.X86_64.Entry (copyPC base) t, entry.count = n := by
  have g := e.stack
  refine ⟨⟨h.pc,h.live,h.df,?_,n,?_,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  · intro i fit
    exact (h.fixed.same e (e.off.mp (r.separate i fit))).trans (r.loaded i fit)
  · rw [h.ptr,h.amount]
  · rw [h.fromAddr];exact span.bound
  · rw [h.dest];exact g.segment (by omega) (by omega)
  · rw [h.dest,h.fromAddr]
    exact fun a hit x => span.apart a x (inStack (i:=k) (j:=n) g (by omega) _ hit)
  · rw [h.dest]
    intro a hit i fit eq
    subst a
    exact e.off.mp (r.separate i fit) (inStack (i:=k) (j:=n) g (by omega) _ hit)
  · rw [h.dest,h.sp]
    exact fun _ hit => g.avoid (i:=k) (j:=n) (k:=1528) (l:=8) (by omega) (by decide) (by omega) hit
  · rw [h.dest,h.ptr]
    exact fun _ hit => g.avoid (i:=k) (j:=n) (k:=1856) (l:=8) (by omega) (by decide) (by omega) hit
  · rw [h.sp,spot,g.mod16 (by decide)]
  · rw [h.dest,h.fromAddr,h.ptr]
    exact ⟨g.mod8 (by omega) aligned,al,g.mod8 (by decide) (by decide)⟩
  · rw [h.sp,h.saved];exact e.codeValid ret resume

def copyLog (base : Val) (s : Cpu) (src : Val) (k n : Nat) :=
  Quic.Copy.X86_64.expectedTrace (copyPC base) (spot s k) src (spot s 1856) (spot s 1528) n

theorem copyLength (base : Val) (s : Cpu) (src : Val) (k n : Nat) :
    (copyLog base s src k n).length = n+4 := by
  simp [copyLog,Quic.Copy.X86_64.expectedTrace,Quic.Copy.X86_64.transfers]

theorem ForCopy.run (h : ForCopy base s t src k n ret) (e : Entry os base s) (r : CopyCode base s)
    (span : Span (bottom s) 1936 src n) (al : src.toNat%8 = 0)
    (lo : 1592 ≤ k) (hi : k+n ≤ 1664) (aligned : k%8 = 0) (resume : ret < 429) :
    ∃ u, Quic.Copy.X86_64.Executes (copyPC base) (copyLog base s src k n) t u ∧ At base s u ret ∧
      Delta (bottom s) k n t.mem.read u.mem.read ∧
      ∀ i < n, u.mem.read (atByte (spot s k) i) = s.mem.read (atByte src i) := by
  obtain ⟨entry,eq⟩ := h.entry e r span al lo hi aligned resume
  obtain ⟨u,run,rip,live,regs,same,data⟩ := Quic.Copy.X86_64.call _ _ entry
  rw [h.dest,h.fromAddr,h.ptr,h.sp,eq] at run
  rw [h.sp,h.saved] at rip
  rw [h.dest,h.fromAddr,eq] at data
  have d : Delta (bottom s) k n t.mem.read u.mem.read := by
    intro a off
    rw [data,if_neg (show ¬ Quic.Copy.Inside (spot s k) n a from off)]
  refine ⟨u,run,⟨rip,live,(congrArg (fun z => z.1.df) same).trans h.df,?_,?_,?_,?_,
    h.fixed.next e d (by omega)⟩,d,?_⟩
  · rw [regs]
    change t.regs.rsp + 8 = _
    rw [h.sp]
    exact plus _ 1528 8
  · rw [regs];exact h.size
  · rw [regs];exact h.dst
  · rw [regs];exact h.cid
  · intro i fit
    have valid : (spot s k).toNat + n ≤ 2^64 := e.stack.segment (by omega) (by omega)
    rw [data,if_pos (show Quic.Copy.Inside (spot s k) n _ from inside valid fit)]
    have diff : (atByte (spot s k) i).toNat - (spot s k).toNat = i := by
      rw [Quic.DeriveKeys.pos valid fit]; omega
    rw [diff]
    exact h.fixed.same e (span.away fit)

#print axioms ForCopy.run
end Quic.InitialDerive.X86_64
