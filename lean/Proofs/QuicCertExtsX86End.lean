import Proofs.QuicCertExtsX86Opening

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



structure EndFields (a : Invocation os) (s : Cpu) (pc : Nat) (r : Result) : Prop where
  live : Live a s pc
  first : s.regs.r8 = lo r
  last : s.regs.r9 = hi r

def resultLog (b : Buffers) (os : OS) : List Event :=
  [⟨b.entry + 842,5,[(.read,b.slot os.profile 48,8)]⟩,
   ⟨b.entry + 847,5,[(.read,b.slot os.profile 56,8)]⟩]

theorem resultScope (e : Loaded load a) :
    Scoped os.profile a.b (resultLog a.b os) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 842) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.slot os.profile 48,8) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
  refine Scoped.cons (g.observed (d := 847) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.slot os.profile 56,8) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
  exact Scoped.empty

theorem readResult (e : Loaded load a) {r : Result} (h : Live a s 842)
    (result : Accumulator os.profile a.b (bytes s.mem) r) :
    ∃ t, Runs a (resultLog a.b os) s t ∧ EndFields a t 852 r := by
  have g := e.geometry
  have slot0 := (g.slotInside (off := 48) (n := 8) (by decide) (by decide)).2
  have slot1 := (g.slotInside (off := 56) (n := 8) (by decide) (by decide)).2
  have p := h.atPC
  have ptr0 : s.regs.rsp+80 = a.b.slot os.profile 48 := by
    rw [h.stack];exact slotAt a.b os 48
  have val0 : s.mem.readSize .q (s.regs.rsp+80) = lo r := by
    rw [ptr0,read_word _ _ (subvalid g.stack slot0),result.beginWord]
  have ptr1 : s.regs.rsp+88 = a.b.slot os.profile 56 := by
    rw [h.stack];exact slotAt a.b os 56
  have val1 : s.mem.readSize .q (s.regs.rsp+88) = hi r := by
    rw [ptr1,read_word _ _ (subvalid g.stack slot1),result.endWord]
  let u202 := op4c8b442450 s
  have r201 := site201 e p
  have p202 : At a u202 847 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 5 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u203 := op4c8b4c2458 u202
  have r202 := site202 e p202
  have p203 : At a u203 852 := by
    refine ⟨?_,p202.live,p202.frame⟩
    change u202.rip + 5 = _
    rw [p202.pc,BitVec.add_assoc]
    rfl
  have run := r201.append (r202)
  have ptr : u202.regs.rsp+88 = a.b.slot os.profile 56 := ptr1
  simp only [observe,p.pc,p202.pc,List.cons_append,List.nil_append,Ea.addr,Ea.offset,Regs.get,Size.bytes,
    Bool.false_eq_true,if_false,show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _,ptr0,ptr] at run
  exact ⟨u203,run,⟨p203,h.stack,h.bank,h.ambient,h.out⟩,val0,val1⟩

def presentLog (b : Buffers) : List Event := [⟨b.entry + 852,3,[]⟩,
   ⟨b.entry + 855,2,[]⟩]
def markLog (b : Buffers) : List Event := [⟨b.entry + 857,5,[]⟩,
   ⟨b.entry + 862,2,[]⟩]

theorem presentScope (e : Loaded load a) :
    Scoped os.profile a.b (presentLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 852) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 855) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty
theorem markScope (e : Loaded load a) :
    Scoped os.profile a.b (markLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 857) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 862) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem checkPresence (e : Loaded load a) {r : Result} (c : EndFields a s 852 r)
    :
    ∃ t, Runs a (presentLog a.b) s t ∧ EndFields a t (if lo r = 0 then 864 else 857) r := by
  have h := c.live
  have p := h.atPC
  let u204 := op4d85c0 s
  have r203 := site203 e p
  have p204 : At a u204 855 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site204 e p204
  have cond : Cc.e.eval u204.flags = decide (lo r = 0) := by
    change Cc.e.eval (Flags.logic .q s.regs.r8 s.undefBit.1 s.flags) = _
    rw [testZero,c.first]
  let dest := a.b.entry + BitVec.ofNat 64 (if lo r = 0 then 864 else 857)
  let z := {u204 with rip := dest}
  have jump : op7407 u204 = z := by
    unfold op7407 z dest
    rw [cond,p204.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 855#64 + 2 + 7 = a.b.entry + BitVec.ofNat 64 864 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 864 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r203.append q
  simp only [observe,p.pc,p204.pc,List.cons_append,List.nil_append] at path
  exact ⟨z,path,⟨⟨rfl,p.live,p.frame⟩,h.stack,h.bank,h.ambient,h.out⟩,c.first,c.last⟩

theorem markFound (e : Loaded load a) {r : Result} (c : EndFields a s 857 r) (found : r.found = true) :
    ∃ t, Runs a (markLog a.b) s t ∧ Answer a t r := by
  have h := c.live
  have one : flag r = 1 := by simp [flag,found]
  have p := h.atPC
  let u206 := opb901000000 s
  have r205 := site205 e p
  have p206 : At a u206 862 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 5 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have target : u206.rip+2+8 = a.b.entry + BitVec.ofNat 64 872 := by
    rw [p206.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have q := site206 e p206 (by rw [target];exact canonicalSite e 872 (by decide))
  have path := r205.append q
  simp only [observe,p.pc,p206.pc,List.cons_append,List.nil_append] at path
  refine ⟨_,path,⟨⟨target,p.live,p.frame⟩,h.stack,h.bank,h.ambient,h.out⟩,one.symm,c.first,c.last⟩

end Quic.CertExts.X86_64
