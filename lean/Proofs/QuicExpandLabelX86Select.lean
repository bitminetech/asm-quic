import Proofs.QuicExpandLabelX86Bytes
import Proofs.QuicExpandLabelX86Words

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

theorem Moved.before {z : Cpu} (h : Moved base s z u src dst n pc)
    (mem : z.mem = t.mem) (ctx : z.regs.r13 = t.regs.r13) : Moved base s t u src dst n pc := by
  have a := h.after
  refine ⟨⟨a.pcEq,a.live,a.df,a.sp,a.context.trans ctx,a.stable⟩,h.endPtr,?_,?_⟩
  · rw [← mem];exact h.frame
  · rw [← mem];exact h.data

def selectLog163 (base : Val) (s : Cpu) (src dst : Val) (n : Nat) : List Segment :=
  .body (checkLog163 base) ::
    if alignedPair dst src then wordsLog174 base s src dst n
    else [.body (bytesLog225 base src dst n)]

theorem select163 (e : Entry os base s) (arm : Armed base s t src dst n 163)
    (g : Route s src dst n) :
    ∃ u, Outer base t (selectLog163 base s src dst n) u ∧ Moved base s t u src dst n 233 := by
  unfold selectLog163
  split
  next al =>
    obtain ⟨z,check,b,mem,ctx⟩ := check163Words e arm al
    obtain ⟨u,run,r⟩ := words174 e b g al
    exact ⟨u,.cons (.body check) run,r.before mem ctx⟩
  next al =>
    obtain ⟨z,check,b,mem,ctx⟩ := check163Bytes e arm al
    obtain ⟨u,run,r⟩ := bytes225 e b g
    exact ⟨u,.cons (.body check) (.cons (.body run) (.done _)),r.before mem ctx⟩

def selectLog250 (base : Val) (s : Cpu) (src dst : Val) (n : Nat) : List Segment :=
  .body (checkLog250 base) ::
    if alignedPair dst src then wordsLog261 base s src dst n
    else [.body (bytesLog312 base src dst n)]

theorem select250 (e : Entry os base s) (arm : Armed base s t src dst n 250)
    (g : Route s src dst n) :
    ∃ u, Outer base t (selectLog250 base s src dst n) u ∧ Moved base s t u src dst n 320 := by
  unfold selectLog250
  split
  next al =>
    obtain ⟨z,check,b,mem,ctx⟩ := check250Words e arm al
    obtain ⟨u,run,r⟩ := words261 e b g al
    exact ⟨u,.cons (.body check) run,r.before mem ctx⟩
  next al =>
    obtain ⟨z,check,b,mem,ctx⟩ := check250Bytes e arm al
    obtain ⟨u,run,r⟩ := bytes312 e b g
    exact ⟨u,.cons (.body check) (.cons (.body run) (.done _)),r.before mem ctx⟩

def selectLog442 (base : Val) (s : Cpu) (src dst : Val) (n : Nat) : List Segment :=
  .body (checkLog442 base) ::
    if alignedPair dst src then wordsLog453 base s src dst n
    else [.body (bytesLog504 base src dst n)]

theorem select442 (e : Entry os base s) (arm : Armed base s t src dst n 442)
    (g : Route s src dst n) :
    ∃ u, Outer base t (selectLog442 base s src dst n) u ∧ Moved base s t u src dst n 512 := by
  unfold selectLog442
  split
  next al =>
    obtain ⟨z,check,b,mem,ctx⟩ := check442Words e arm al
    obtain ⟨u,run,r⟩ := words453 e b g al
    exact ⟨u,.cons (.body check) run,r.before mem ctx⟩
  next al =>
    obtain ⟨z,check,b,mem,ctx⟩ := check442Bytes e arm al
    obtain ⟨u,run,r⟩ := bytes504 e b g
    exact ⟨u,.cons (.body check) (.cons (.body run) (.done _)),r.before mem ctx⟩

end Quic.ExpandLabel.X86_64
