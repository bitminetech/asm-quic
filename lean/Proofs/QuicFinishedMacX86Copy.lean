import Proofs.QuicFinishedMacX86Store
import Proofs.QuicCopyX86_64

namespace Quic.FinishedMac.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.FinishedMac.Registered
open Quic.HkdfExtract (atByte within Delta inside plus Header)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

variable {link : LinkProfile}

open Quic.ExpandLabel (collect_eq)

theorem ForCopy.entry (h : ForCopy base s t) (e : Entry os base s) (r : Supply os link base s) :
    ∃ entry : Quic.Copy.X86_64.Entry (copyPC base) t, entry.count = 32 := by
  have g := e.stack
  have align := g.aligned
  refine ⟨⟨h.pc,h.live,h.df,?_,32,?_,by decide,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  · intro i hi
    have f := r.copySeparate i hi
    exact (h.data.result.frame _ (e.off.mp f.1) f.2.1).trans (r.copyLoaded i hi)
  · rw [h.ptr,h.size];rfl
  · rw [h.fromAddr]
    exact e.layout.2.2.2.2.2.2.1
  · rw [h.dest]
    exact g.segment (by decide) (by decide)
  · rw [h.dest,h.fromAddr]
    exact fun a hit => e.noDigest (e.buffers.stackMsg a hit)
  · rw [h.dest]
    intro p hit i hi eq
    subst p
    exact e.off.mp (r.copySeparate i hi).1 (e.buffers.stackMsg _ hit)
  · rw [h.dest,h.sp]
    exact fun _ hit => g.avoid (i:=1552) (j:=32) (k:=1432) (l:=8) (by decide) (by decide) (by decide) hit
  · rw [h.dest,h.ptr]
    exact fun _ hit => g.avoid (i:=1552) (j:=32) (k:=1744) (l:=8) (by decide) (by decide) (by decide) hit
  · rw [h.sp,spot,g.index (by decide)]
    omega
  · rw [h.dest,h.fromAddr,h.ptr]
    refine ⟨e.pair.1,e.pair.2,?_⟩
    rw [spot,g.index (by decide)]
    omega
  · rw [h.sp,h.ret]
    exact e.codeValid 179 (by decide)

def copyLog (base : Val) (s : Cpu) :=
  Quic.Copy.X86_64.expectedTrace (copyPC base) (spot s 1552) (s.regs.rbp+616) (spot s 1744) (spot s 1432) 32

structure Packed (base : Val) (s : Cpu) (m : Mem) : Prop where
  saves : Saves s m
  headers : Headers s m
  result : Staged (bottom s) 1824 (pointers base s) (count s) s.mem.read m.read

structure AfterCopy (base : Val) (s t : Cpu) (n : Nat) : Prop where
  pc : t.rip = atByte base n
  live : t.ms = none
  df : t.flags.df = false
  sp : t.regs.rsp = spot s 1440
  dst : t.regs.r13 = s.regs.rsi
  data : Packed base s t.mem

theorem ForCopy.run (h : ForCopy base s t) (e : Entry os base s) (r : Supply os link base s) :
    ∃ u, Quic.Copy.X86_64.Executes (copyPC base) (copyLog base s) t u ∧ AfterCopy base s u 179 := by
  obtain ⟨entry,eq⟩ := h.entry e r
  obtain ⟨u,run,rip,live,regs,same,data⟩ := Quic.Copy.X86_64.call _ _ entry
  rw [h.dest,h.fromAddr,h.ptr,h.sp,eq] at run
  rw [h.sp,h.ret] at rip
  rw [h.dest,h.fromAddr,eq] at data
  have d : Delta (bottom s) 1552 32 t.mem.read u.mem.read := by
    intro a off
    rw [data,if_neg (show ¬ Quic.Copy.Inside (spot s 1552) 32 a from off)]
  have kept := h.data.keep e d (by decide) (by decide)
  refine ⟨u,run,rip,live,(congrArg (fun z => z.1.df) same).trans h.df,?_,?_,
    kept.saves,kept.headers,staged e.buffers h.data.result ?_ ?_
      (fun _ => d.outside e.stack (by decide) (by decide))⟩
  · rw [regs]
    change t.regs.rsp + 8 = _
    rw [h.sp]
    exact plus _ 1432 8
  · rw [regs];exact h.dst
  · exact collect_eq (d.payload e.stack (k:=1496) (by decide) (by decide) (by decide))
  · intro i hi
    change u.mem.read (atByte (spot s 1552) i) = _
    have fit : (spot s 1552).toNat + 32 ≤ 2^64 := e.stack.segment (by decide) (by decide)
    rw [data,if_pos (show Quic.Copy.Inside (spot s 1552) 32 _ from inside fit hi)]
    have diff : (atByte (spot s 1552) i).toNat - (spot s 1552).toNat = i := by
      unfold spot
      rw [plus,e.stack.index (by omega),e.stack.index (by decide)]
      omega
    rw [diff]
    rfl

#print axioms ForCopy.run

end Quic.FinishedMac.X86_64
