import Proofs.QuicCertExtsARM64Opening

namespace Quic.CertExts.ARM64

open Arm64
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}



structure EndFields (a : Invocation os) (s : State) (pc : Nat) (r : Result) : Prop where
  live : Live a s pc
  first : reg s 4 = lo r
  last : reg s 5 = hi r

def resultLog (b : Buffers) (os : OS) : List Event :=
  [⟨b.entry + 712,4,[(.read,b.slot os.profile 48,16)]⟩]

theorem resultScope (e : Loaded load a) :
    Scoped os.profile a.b (resultLog a.b os) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 712) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.slot os.profile 48,16) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
  exact Scoped.empty

theorem readResult (e : Loaded load a) {r : Result} (h : Live a s 712)
    (result : Accumulator os.profile a.b (bytes s.mem) r) :
    ∃ t, Runs a (resultLog a.b os) s t ∧ EndFields a t 716 r := by
  have g := e.geometry
  have slot0 := (g.slotInside (off := 48) (n := 8) (by decide) (by decide)).2
  have slot1 := (g.slotInside (off := 56) (n := 8) (by decide) (by decide)).2
  have p := h.atPC
  have ptr0 : s.sp+48 = a.b.slot os.profile 48 := by
    rw [h.stack];exact slotAt a.b os 48
  have val0 : s.mem.read64 (s.sp+48) = lo r := by
    rw [ptr0,read_word _ _ (subvalid g.stack slot0),result.beginWord]
  have ptr1 : s.sp+48+8 = a.b.slot os.profile 56 := by
    rw [h.stack,BitVec.add_assoc];exact slotAt a.b os 56
  have val1 : s.mem.read64 (s.sp+48+8) = hi r := by
    rw [ptr1,read_word _ _ (subvalid g.stack slot1),result.endWord]
  let u179 := opa94317e4 s
  have r178 := site178 e p (aligned_sp e h.stack)
    (Framed.read e p.frame _ _ (.inr (.inr (ptr0.symm ▸ slot0))))
    (Framed.read e p.frame _ _ (.inr (.inr (ptr1.symm ▸ slot1))))
  have p179 : At a u179 716 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r178
  simp only [observe,ptr0] at run
  exact ⟨u179,run,⟨p179,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩,val0,val1⟩

def presentLog (b : Buffers) : List Event := [⟨b.entry + 716,4,[]⟩]
def markLog (b : Buffers) : List Event := [⟨b.entry + 720,4,[]⟩,
   ⟨b.entry + 724,4,[]⟩]

theorem presentScope (e : Loaded load a) :
    Scoped os.profile a.b (presentLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 716) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty
theorem markScope (e : Loaded load a) :
    Scoped os.profile a.b (markLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 720) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 724) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem checkPresence (e : Loaded load a) {r : Result} (c : EndFields a s 716 r)
    :
    ∃ t, Runs a (presentLog a.b) s t ∧ EndFields a t (if lo r = 0 then 728 else 720) r := by
  have h := c.live
  have p := h.atPC
  have q := site179 e p
  have cond : (reg s 4 == 0#64) = decide (lo r = 0) := by
    rw [c.first]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,decide_eq_true_eq];exact Iff.rfl
  let dest := a.b.entry + BitVec.ofNat 64 (if lo r = 0 then 728 else 720)
  let z := {s with pc := dest}
  have jump : opb4000064 s = z := by
    unfold opb4000064 z dest
    rw [cond,p.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  exact ⟨z,q,⟨⟨rfl,p.live,p.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩,c.first,c.last⟩

theorem markFound (e : Loaded load a) {r : Result} (c : EndFields a s 720 r) (found : r.found = true) :
    ∃ t, Runs a (markLog a.b) s t ∧ Answer a t r := by
  have h := c.live
  have one : flag r = 1 := by simp [flag,found]
  have p := h.atPC
  let u181 := opd2800023 s
  have r180 := site180 e p
  have p181 : At a u181 724 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have target : u181.pc+16 = a.b.entry + BitVec.ofNat 64 740 := by
    rw [p181.pc,BitVec.add_assoc];rfl
  exact ⟨_,r180.append (site181 e p181),⟨⟨target,p.live,p.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩,one.symm,c.first,c.last⟩

end Quic.CertExts.ARM64
