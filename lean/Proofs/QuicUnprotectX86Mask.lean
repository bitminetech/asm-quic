import Proofs.QuicUnprotectReturnBytes
import Expected.QuicUnprotectX86MaskCode
import Proofs.QuicMaskHeaderX86_64
import Proofs.QuicUnprotectX86Window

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



open Crypto.Baseline (Authority)
variable {auth : Authority}


open Quic.InstallKeys.X86_64 (wordRead)

open Quic.CrxTouches.Registered (read64)
open Quic.MaskHeader.X86_64 (fixedTrace)

open Quic.MaskHeader.X86_64 (argument byteImage memoryImage)

structure Calling (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = maskPC base
  live : t.ms = none
  df : t.flags.df = false
  sp : t.regs.rsp = spot s 1616
  ret : t.mem.readSize .q (spot s 1616) = base+247
  buf : t.regs.rbp = s.regs.rsi
  pn : t.regs.r12 = s.regs.rdx
  work : t.mem.readSize .q (spot s 1632) = s.regs.r8
  dst : argument t 0 = (pointers s).hp.sample
  count : argument t 1 = (pointers s).count
  mask : argument t 2 = (pointers s).hp.mask
  stable : Stable s t.mem
  data : Gathering (bottom s) 1736 (pointers s) s.mem.read t.mem.read 4

def maskCallLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+242,5,[(.write,spot s 1624-8,8)]⟩]

theorem maskCall (e : Entry os base s) (g : MaskCode base s) (h : Filling base s t 242 4) :
    ∃ u, Path base t (maskCallLog base s) u ∧ Calling base s u := by
  have can : canonical (maskPC base) = true := by simpa [atByte] using g.valid 0 (by decide)
  let u := invoke s t (maskPC base) (base+247)
  have d : Delta (bottom s) 1616 8 t.mem.read u.mem.read :=
    stored t.mem s e (base+247) (by decide)
  refine ⟨u,call242 (t:=t) (h.stable.code e) h.rip h.live h.sp can,rfl,h.live,h.df,rfl,
    read_write_word _ _ _,h.buf,h.pn,(wordKept e d (by decide) (by decide) (by decide)).trans h.work,
    h.dst,h.count,h.mask,h.stable.push e d,⟨⟨keepMask e h.data.masked d (by decide),?_⟩,?_,?_⟩⟩
  · exact (Quic.InstallKeys.wordSame (fun i hi => pushOff e d (e.buffers.count.away hi))).trans h.data.width
  · exact (pushOff e d (by simpa [atByte] using e.buffers.dst.away (i:=0) (by decide))).trans h.data.first
  · intro i hi
    exact (pushOff e d (e.buffers.dst.away (by omega))).trans (h.data.window _ hi)

theorem maskImage (e : Entry os base s) (g : MaskCode base s) (h : Stable s m) :
    memoryImage (maskPC base) m = byteImage := by
  refine Eq.trans ?_ g.image
  unfold memoryImage
  apply List.map_congr_left
  intro i hi
  exact congrArg UInt8.ofBitVec (h.clearRead e (g.clear i (List.mem_range.mp hi)))

theorem bindMask (e : Entry os base s) (g : MaskCode base s) (h : Calling base s t) :
    Quic.MaskHeader.X86_64.Entry (maskPC base) t (maskRead s) (maskWrite s) (maskExec base) := by
  have low : t.regs.rsp.toNat = s.regs.rsp.toNat-1728+1616 := by rw [h.sp,e.slot (by decide)]
  have lo := e.stackLower
  have hi := e.stackUpper
  have cb := e.buffers.child (Nat.le_refl _)
  have ret : t.mem.readSize .q t.regs.rsp = base+247 := by rw [h.sp,h.ret]
  have room : t.regs.rsp.toNat + 8 ≤ 2^64 := by omega
  have cases (r : Fin 3) : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  refine ⟨h.live,maskImage e g h.stable,h.pc,g.valid,?_,?_,?_,h.df,?_,g.bound,room,
    ?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [ret];exact e.codeValid 247 (by decide)
  · intro r;rcases cases r with rfl|rfl|rfl
    · rw [h.dst];exact cb.sampleAligned
    · rw [h.count];exact e.buffers.countAligned
    · rw [h.mask];exact cb.maskAligned
  · have := e.stackAligned;omega
  · intro r;rcases cases r with rfl|rfl|rfl
    · rw [h.dst];exact e.buffers.headBound
    · rw [h.count];exact e.buffers.count.bound
    · rw [h.mask];exact e.buffers.maskBound
  · intro r i small
    left
    rcases cases r with rfl|rfl|rfl
    · rw [h.dst];exact inside (by have := e.buffers.scratch.bound;omega) (by omega)
    · rw [h.count];have hit := e.buffers.countInside (inside e.buffers.count.bound small)
      change within _ _ (atByte _ i)
      unfold within at *;exact ⟨hit.1,by omega⟩
    · rw [h.mask]
      change within _ _ (atByte _ i)
      rw [within,index e.buffers.maskBound small,e.buffers.maskAt,e.buffers.sampleAt];omega
  · intro i small;rw [h.dst];exact inside e.buffers.headBound small
  · intro i small;right;rw [h.sp] at room ⊢;exact inside room small
  · exact fun _ small => inside g.bound small
  · intro r ne
    rcases cases r with rfl|rfl|rfl
    · contradiction
    · rw [h.count,h.dst];exact fun _ _ a b => e.buffers.countSep a b
    · rw [h.mask,h.dst];exact fun _ _ a b => e.buffers.maskSep a b
  · rw [h.sp,h.dst]
    intro i j a b eq
    apply e.buffers.headAway b
    rw [show atByte (pointers s).hp.sample j = atByte (spot s 1616) i from eq.symm,spot,plus]
    exact e.absolute (by omega)
  · rw [h.dst]
    intro i j a b eq
    apply (g.clear i a).2
    rw [show atByte (maskPC base) i = atByte (pointers s).hp.sample j from eq]
    exact .inr (inside e.buffers.scratch.bound (by omega))
  · unfold Quic.MaskHeader.X86_64.readArgument
    rw [h.count,wordRead,h.data.width];exact (width_ok _ _).1

end Quic.Unprotect.X86_64
