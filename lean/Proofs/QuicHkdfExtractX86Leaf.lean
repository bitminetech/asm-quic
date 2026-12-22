import Proofs.QuicHkdfExtractX86Zone
import Proofs.QuicCopyX86Baseline
import Proofs.QuicZeroX86Baseline

namespace Quic.HkdfExtract.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.HkdfExtract.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

structure Leaf (base : Val) (s t : Cpu) (k ret : Nat) : Prop where
  live : t.ms = none
  df : t.flags.df = false
  sp : t.regs.rsp = spot s 840
  salt : t.regs.rbx = s.regs.rdi
  ikm : t.regs.rbp = s.regs.rsi
  dst : t.regs.r12 = s.regs.rdx
  fixed : Fixed s t.mem
  dest : t.regs.rdi = spot s k
  amount : t.mem.readSize .q (spot s 1152) = 32
  retPC : t.mem.readSize .q (spot s 840) = atByte base ret
  site : ret < 371
  lo : 904 ≤ k
  hi : k+32 ≤ 992
  aligned : k%8 = 0

theorem zeroArgs (e : Entry os base s) (h : Leaf base s t k ret)
    (pc : t.rip = zeroPC base) (arg : t.regs.rsi = spot s 1152) :
    ∃ entry : Quic.Zero.X86_64.Entry (zeroPC base) t, entry.count = 32 := by
  have lo := h.lo
  have hi := h.hi
  have g := e.area.stack
  refine ⟨⟨pc,h.live,h.df,?_,32,?_,by decide,?_,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  · intro i hi
    exact (h.fixed.same e (e.off.mp (e.zeroSeparate i hi).1.1)).trans (e.zeroLoaded i hi)
  · rw [arg,h.amount];rfl
  · rw [h.dest];exact g.segment (by omega) (by omega)
  · rw [h.dest]
    intro p hit i hlen same
    subst p
    exact e.off.mp (e.zeroSeparate i hlen).1.1 (g.sub (i:=k) (j:=32) (by omega) (by omega) _ hit)
  · rw [h.dest,h.sp]
    exact fun _ hit => g.avoid (i:=k) (j:=32) (k:=840) (l:=8) (by omega) (by decide) (by omega) hit
  · rw [h.dest,arg]
    exact fun _ hit => g.avoid (i:=k) (j:=32) (k:=1152) (l:=8) (by omega) (by decide) (by omega) hit
  · rw [h.sp];exact g.mod16 (by decide)
  · rw [h.dest,arg]
    exact ⟨g.mod8 (by omega) h.aligned,g.mod8 (by decide) (by decide)⟩
  · rw [h.sp,h.retPC];exact e.codeValid _ h.site

def zeroLog (base : Val) (s : Cpu) (k : Nat) :=
  Quic.Zero.X86_64.expectedTrace (zeroPC base) (spot s k) (spot s 1152) (spot s 840) 32

theorem zeroLeaf (e : Entry os base s) (h : Leaf base s t k ret)
    (pc : t.rip = zeroPC base) (arg : t.regs.rsi = spot s 1152) :
    ∃ u, Quic.Zero.X86_64.Executes (zeroPC base) (zeroLog base s k) t u ∧
      At base s u ret ∧ Delta (bottom s) k 32 t.mem.read u.mem.read ∧
      ∀ i < 32, u.mem.read (atByte (spot s k) i) = 0 := by
  obtain ⟨entry,eq⟩ := zeroArgs e h pc arg
  obtain ⟨u,run,rip,live,regs,same,data⟩ := Quic.Zero.X86_64.call _ _ entry
  rw [h.dest,arg,h.sp,eq] at run
  rw [h.sp,h.retPC] at rip
  rw [h.dest,eq] at data
  have lo := h.lo
  have hi := h.hi
  have d : Delta (bottom s) k 32 t.mem.read u.mem.read := by
    intro a off
    rw [data,if_neg (show ¬ Quic.Zero.Inside (spot s k) 32 a from off)]
  refine ⟨u,run,⟨rip,live,(congrArg (fun z => z.1.df) same).trans h.df,?_,?_,?_,?_,
    h.fixed.next e d (by omega)⟩,d,?_⟩
  · rw [regs]
    change t.regs.rsp + 8 = _
    rw [h.sp];unfold spot atByte;bv_omega
  · rw [regs];exact h.salt
  · rw [regs];exact h.ikm
  · rw [regs];exact h.dst
  · intro i hi'
    have fit : (spot s k).toNat + 32 ≤ 2^64 := e.area.stack.segment (by omega) (by omega)
    rw [data,if_pos (show Quic.Zero.Inside (spot s k) 32 _ from inside fit hi')]

theorem copyArgs (e : Entry os base s) (h : Leaf base s t k ret)
    (pc : t.rip = copyPC base) (arg : t.regs.rdx = spot s 1152)
    (hr : t.regs.rsi = src) (source : Source (bottom s) 1232 src)
    (ne : src ≠ 0) (aligned : src.toNat%8 = 0) :
    ∃ entry : Quic.Copy.X86_64.Entry (copyPC base) t, entry.count = 32 := by
  have lo := h.lo
  have hi := h.hi
  have g := e.area.stack
  refine ⟨⟨pc,h.live,h.df,?_,32,?_,by decide,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  · intro i hi
    exact (h.fixed.same e (e.off.mp (e.copySeparate i hi).1.1)).trans (e.copyLoaded i hi)
  · rw [arg,h.amount];rfl
  · rw [hr];exact (source ne).1
  · rw [h.dest];exact g.segment (by omega) (by omega)
  · rw [h.dest,hr]
    exact fun a hit overlap => (source ne).2 a overlap (g.sub (i:=k) (j:=32) (by omega) (by omega) _ hit)
  · rw [h.dest]
    intro p hit i hlen same
    subst p
    exact e.off.mp (e.copySeparate i hlen).1.1 (g.sub (i:=k) (j:=32) (by omega) (by omega) _ hit)
  · rw [h.dest,h.sp]
    exact fun _ hit => g.avoid (i:=k) (j:=32) (k:=840) (l:=8) (by omega) (by decide) (by omega) hit
  · rw [h.dest,arg]
    exact fun _ hit => g.avoid (i:=k) (j:=32) (k:=1152) (l:=8) (by omega) (by decide) (by omega) hit
  · rw [h.sp];exact g.mod16 (by decide)
  · rw [h.dest,hr,arg]
    exact ⟨g.mod8 (by omega) h.aligned,aligned,g.mod8 (by decide) (by decide)⟩
  · rw [h.sp,h.retPC];exact e.codeValid _ h.site

def copyLog (base : Val) (s : Cpu) (src : Val) (k : Nat) :=
  Quic.Copy.X86_64.expectedTrace (copyPC base) (spot s k) src (spot s 1152) (spot s 840) 32

theorem copyLeaf (e : Entry os base s) (h : Leaf base s t k ret)
    (pc : t.rip = copyPC base) (arg : t.regs.rdx = spot s 1152)
    (hr : t.regs.rsi = src) (source : Source (bottom s) 1232 src)
    (ne : src ≠ 0) (aligned : src.toNat%8 = 0) :
    ∃ u, Quic.Copy.X86_64.Executes (copyPC base) (copyLog base s src k) t u ∧
      At base s u ret ∧ Delta (bottom s) k 32 t.mem.read u.mem.read ∧
      Filled s.mem.read u.mem.read src (spot s k) := by
  obtain ⟨entry,eq⟩ := copyArgs e h pc arg hr source ne aligned
  obtain ⟨u,run,rip,live,regs,same,data⟩ := Quic.Copy.X86_64.call _ _ entry
  rw [h.dest,hr,arg,h.sp,eq] at run
  rw [h.sp,h.retPC] at rip
  rw [h.dest,hr,eq] at data
  have lo := h.lo
  have hi := h.hi
  have d : Delta (bottom s) k 32 t.mem.read u.mem.read := by
    intro a off
    rw [data,if_neg (show ¬ Quic.Copy.Inside (spot s k) 32 a from off)]
  refine ⟨u,run,⟨rip,live,(congrArg (fun z => z.1.df) same).trans h.df,?_,?_,?_,?_,
    h.fixed.next e d (by omega)⟩,d,?_⟩
  · rw [regs]
    change t.regs.rsp + 8 = _
    rw [h.sp];unfold spot atByte;bv_omega
  · rw [regs];exact h.salt
  · rw [regs];exact h.ikm
  · rw [regs];exact h.dst
  · apply Filled.copy ne
    intro i hi'
    have fit : (spot s k).toNat + 32 ≤ 2^64 := e.area.stack.segment (by omega) (by omega)
    rw [data,if_pos (show Quic.Copy.Inside (spot s k) 32 _ from inside fit hi')]
    have delta : (atByte (spot s k) i).toNat - (spot s k).toNat = i := by
      rw [atByte,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
    rw [delta]
    exact h.fixed.source e source ne hi'

end Quic.HkdfExtract.X86_64
