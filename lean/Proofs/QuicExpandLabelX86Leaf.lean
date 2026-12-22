import Proofs.QuicExpandLabelX86Jump
import Proofs.QuicCopyX86Baseline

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

open Quic.SendVN (alignedPair)

structure Leaf (base : Val) (s t : Cpu) (src dst : Val) (n ret : Nat) : Prop where
  live : t.ms = none
  df : t.flags.df = false
  sp : t.regs.rsp = spot s 856
  fixed : Fixed s t.mem
  dest : t.regs.rdi = dst
  source : t.regs.rsi = src
  amount : t.mem.readSize .q (spot s 1360) = BitVec.ofNat 64 n
  retPC : t.mem.readSize .q (spot s 856) = atByte base ret
  site : ret < 530
  pc : t.rip = copyPC base
  arg : t.regs.rdx = spot s 1360

theorem copyArgs (e : Entry os base s) (h : Leaf base s t src dst n ret)
    (g : Route s src dst n) (al : alignedPair dst src) :
    ∃ entry : Quic.Copy.X86_64.Entry (copyPC base) t, entry.count = n := by
  have bound := g.bound
  have st := e.area.stack
  refine ⟨⟨h.pc,h.live,h.df,?_,n,?_,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  · intro i hi
    exact (h.fixed.same e (e.off.mp (e.copySeparate i hi).1.1)).trans (e.copyLoaded i hi)
  · rw [h.arg,h.amount]
  · rw [h.source];exact g.source
  · rw [h.dest];exact g.dest
  · rw [h.dest,h.source];exact g.apart
  · rw [h.dest]
    intro p hit i hlen same
    subst p
    exact g.safe _ hit (.inl (e.copySeparate i hlen).1)
  · rw [h.dest,h.sp]
    intro p hit i hi eq
    subst p
    exact (g.dstFree _ hit).1 (inside (st.segment (i:=856) (by decide) (by decide)) hi)
  · rw [h.dest,h.arg]
    intro p hit i hi eq
    subst p
    exact (g.dstFree _ hit).2 (inside (st.segment (i:=1360) (by decide) (by decide)) (by omega))
  · rw [h.sp];exact st.mod16 (by decide)
  · rw [h.dest,h.source,h.arg]
    exact ⟨al.1,al.2,st.mod8 (by decide) (by decide)⟩
  · rw [h.sp,h.retPC];exact e.codeValid _ h.site

def copyLog (base : Val) (s : Cpu) (src dst : Val) (n : Nat) :=
  Quic.Copy.X86_64.expectedTrace (copyPC base) dst src (spot s 1360) (spot s 856) n

theorem copyLeaf (e : Entry os base s) (h : Leaf base s t src dst n ret)
    (g : Route s src dst n) (al : alignedPair dst src) :
    ∃ u, Quic.Copy.X86_64.Executes (copyPC base) (copyLog base s src dst n) t u ∧
      After base s t u ret ∧ Changed t.mem u.mem src dst n := by
  obtain ⟨entry,eq⟩ := copyArgs e h g al
  obtain ⟨u,run,rip,live,regs,same,data⟩ := Quic.Copy.X86_64.call _ _ entry
  rw [h.dest,h.source,h.arg,h.sp,eq] at run
  rw [h.sp,h.retPC] at rip
  rw [h.dest,h.source,eq] at data
  have d : Changed t.mem u.mem src dst n := by
    constructor
    · intro a off
      rw [data,if_neg (show ¬ Quic.Copy.Inside dst n a from off)]
    · intro i hi
      have fit := g.dest
      rw [data,if_pos (show Quic.Copy.Inside dst n _ from inside fit hi)]
      have delta : (atByte dst i).toNat - dst.toNat = i := by
        rw [atByte,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
        omega
      rw [delta]
      rfl
  refine ⟨u,run,⟨rip,live,(congrArg (fun z => z.1.df) same).trans h.df,?_,?_,
    d.stable g (h.fixed.stable e)⟩,d⟩
  · rw [regs]
    change t.regs.rsp + 8 = _
    rw [h.sp];unfold spot atByte;bv_omega
  · rw [regs]

end Quic.ExpandLabel.X86_64
