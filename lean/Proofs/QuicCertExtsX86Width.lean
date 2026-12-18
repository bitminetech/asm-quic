import Proofs.QuicCertExtsX86Measured

namespace Quic.CertExts.X86_64

open X86
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}



structure Width (a : Invocation os) (s : Cpu) (off i pos width stop n : Nat) : Prop where
  ready : Ready a s off (pos+width) n
  limit : s.regs.r13 = BitVec.ofNat 64 stop
  first : wordAt (bytes s.mem) (localAt a.b 0) = BitVec.ofNat 64 pos
  widthWord : s.regs.r9 = BitVec.ofNat 64 width
  cursor : s.regs.r8 = BitVec.ofNat 64 pos

def widthLog (b : Buffers) : List Event :=
  [⟨b.entry + 313,4,[(.write,localAt b 0,8)]⟩,
   ⟨b.entry + 317,3,[]⟩,
   ⟨b.entry + 320,3,[]⟩,
   ⟨b.entry + 323,6,[]⟩]

theorem widthScope (e : Loaded load a) :
    Scoped os.profile a.b (widthLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 313) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,localAt a.b 0,8) from .inr (localCell g (by decide)).1))) ?_
  refine Scoped.cons (g.observed (d := 317) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 320) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 323) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem widthTest (e : Loaded load a) {i n tag pos width stop : Nat}
    (c : Ready a s 313 i n) (lim : s.regs.r13 = BitVec.ofNat 64 stop)
    (vals : Values s tag pos (pos+width)) (small : width ≤ 2048) :
    ∃ t, Runs a (widthLog a.b) s t ∧ Work os.profile a.b (bytes s.mem) (bytes t.mem) ∧
      Width a t (if width = 0 then 864 else 329) i pos width stop n := by
  have h := c.active
  have test : BitVec.ofNat 64 width = 0#64 ↔ width = 0 :=
    natWord (j := 0) (by omega) (by decide)
  have p := h.atPC
  let u75 := op4c890424 s
  have r74 := site74 e p
  have ptr : s.regs.rsp+0 = localAt a.b 0 := by rw [h.stack];rfl
  obtain ⟨fr,bank,work,first,_⟩ := putLocal e (d := 0) (v := BitVec.ofNat 64 pos)
    (t := u75) (by decide) p.frame h.bank (by unfold u75 op4c890424;rw [ptr,vals.firstWord])
  have p75 : At a u75 317 := by
    refine ⟨?_,p.live,fr⟩
    change s.rip + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u76 := op4c89cd u75
  have r75 := site75 e p75
  have p76 : At a u76 320 := by
    refine ⟨?_,p75.live,p75.frame⟩
    change u75.rip + 3 = _
    rw [p75.pc,BitVec.add_assoc]
    rfl
  let u77 := op4d29c1 u76
  have r76 := site76 e p76
  have p77 : At a u77 323 := by
    refine ⟨?_,p76.live,p76.frame⟩
    change u76.rip + 3 = _
    rw [p76.pc,BitVec.add_assoc]
    rfl
  have q := site77 e p77
  have value : u77.regs.r9 = BitVec.ofNat 64 width := by
    change s.regs.r9 - s.regs.r8 = _
    rw [vals.lastWord,vals.firstWord,spanSubtract]
  have flag : Cc.e.eval u77.flags = decide (width = 0) := by
    change Cc.e.eval (Flags.sub .q s.regs.r9 s.regs.r8 s.flags) = _
    rw [sameWord,vals.lastWord,vals.firstWord]
    apply decide_eq_decide.mpr
    rw [← test,←spanSubtract pos width]
    bv_omega
  let dest := a.b.entry + BitVec.ofNat 64 (if width = 0 then 864 else 329)
  let z := {u77 with rip := dest}
  have jump : op0f8417020000 u77 = z := by
    unfold op0f8417020000 z dest
    rw [flag,p77.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 323#64 + 6 + 535 = a.b.entry + BitVec.ofNat 64 864 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 864 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r74.append (r75.append (r76.append (q)))
  simp only [observe,p.pc,p75.pc,p76.pc,p77.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,
    Bool.false_eq_true,if_false,List.cons_append,List.nil_append,ptr] at path
  rw [show localAt a.b 0 + 0 = localAt a.b 0 from BitVec.add_zero _] at path
  have live : Live a z (if width = 0 then 864 else 329) :=
    ⟨⟨rfl,p.live,fr⟩,h.stack,bank,h.ambient,h.out⟩
  exact ⟨z,path,work,⟨live,c.base,vals.lastWord,c.stop,c.table⟩,lim,first,value,vals.firstWord⟩

end Quic.CertExts.X86_64
