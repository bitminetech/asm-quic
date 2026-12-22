import Proofs.QuicExpandLabelX86Rep
import Proofs.QuicExpandLabelX86If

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

def bytesLog225 (base src dst : Val) (n : Nat) : List Event :=
  ⟨base+225,3,[]⟩ :: repLog base src dst 228 n ++ [⟨base+230,3,[]⟩]

theorem bytes225 (e : Entry os base s) (arm : Armed base s t src dst n 225)
    (g : Route s src dst n) :
    ∃ u, Path base t (bytesLog225 base src dst n) u ∧ Moved base s t u src dst n 233 := by
  have h := arm.atSite
  have pc : t.rip = base+225 := h.pc
  have p := single225 (s:=t) (h.fixed.code e) pc h.live
  have atRep : At base s (op225 t) 228 :=
    ⟨by change t.rip+3 = _;rw [pc,BitVec.add_assoc];rfl,h.live,h.df,h.sp,h.fixed⟩
  obtain ⟨mid,q,a,d,endPtr⟩ := moveAll e (by unfold RepSite;decide : RepSite 228) g atRep arm.source arm.dest arm.amount
  have next : mid.rip = base+230 := a.pcEq
  have last := single230 (s:=mid) (a.stable.code e) next a.live
  refine ⟨_,(p.trans q).trans last,⟨?_,a.live,a.df,a.sp,a.context,a.stable⟩,endPtr,
    fun p _ hp => d.frame p hp,d.data⟩
  change mid.rip+3 = _
  rw [next,BitVec.add_assoc];rfl

def bytesLog312 (base src dst : Val) (n : Nat) : List Event :=
  ⟨base+312,3,[]⟩ :: repLog base src dst 315 n ++ [⟨base+317,3,[]⟩]

theorem bytes312 (e : Entry os base s) (arm : Armed base s t src dst n 312)
    (g : Route s src dst n) :
    ∃ u, Path base t (bytesLog312 base src dst n) u ∧ Moved base s t u src dst n 320 := by
  have h := arm.atSite
  have pc : t.rip = base+312 := h.pc
  have p := single312 (s:=t) (h.fixed.code e) pc h.live
  have atRep : At base s (op312 t) 315 :=
    ⟨by change t.rip+3 = _;rw [pc,BitVec.add_assoc];rfl,h.live,h.df,h.sp,h.fixed⟩
  obtain ⟨mid,q,a,d,endPtr⟩ := moveAll e (by unfold RepSite;decide : RepSite 315) g atRep arm.source arm.dest arm.amount
  have next : mid.rip = base+317 := a.pcEq
  have last := single317 (s:=mid) (a.stable.code e) next a.live
  refine ⟨_,(p.trans q).trans last,⟨?_,a.live,a.df,a.sp,a.context,a.stable⟩,endPtr,
    fun p _ hp => d.frame p hp,d.data⟩
  change mid.rip+3 = _
  rw [next,BitVec.add_assoc];rfl

def bytesLog504 (base src dst : Val) (n : Nat) : List Event :=
  ⟨base+504,3,[]⟩ :: repLog base src dst 507 n ++ [⟨base+509,3,[]⟩]

theorem bytes504 (e : Entry os base s) (arm : Armed base s t src dst n 504)
    (g : Route s src dst n) :
    ∃ u, Path base t (bytesLog504 base src dst n) u ∧ Moved base s t u src dst n 512 := by
  have h := arm.atSite
  have pc : t.rip = base+504 := h.pc
  have p := single504 (s:=t) (h.fixed.code e) pc h.live
  have atRep : At base s (op504 t) 507 :=
    ⟨by change t.rip+3 = _;rw [pc,BitVec.add_assoc];rfl,h.live,h.df,h.sp,h.fixed⟩
  obtain ⟨mid,q,a,d,endPtr⟩ := moveAll e (by unfold RepSite;decide : RepSite 507) g atRep arm.source arm.dest arm.amount
  have next : mid.rip = base+509 := a.pcEq
  have last := single509 (s:=mid) (a.stable.code e) next a.live
  refine ⟨_,(p.trans q).trans last,⟨?_,a.live,a.df,a.sp,a.context,a.stable⟩,endPtr,
    fun p _ hp => d.frame p hp,d.data⟩
  change mid.rip+3 = _
  rw [next,BitVec.add_assoc];rfl

end Quic.ExpandLabel.X86_64
