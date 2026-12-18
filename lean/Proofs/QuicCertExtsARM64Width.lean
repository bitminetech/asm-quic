import Proofs.QuicCertExtsARM64Measured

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



structure Width (a : Invocation os) (s : State) (off i pos width stop n : Nat) : Prop where
  ready : Ready a s off i n
  limit : reg s 22 = BitVec.ofNat 64 stop
  first : reg s 25 = BitVec.ofNat 64 pos
  widthWord : reg s 26 = BitVec.ofNat 64 width
  cursor : reg s 5 = BitVec.ofNat 64 (pos+width)

def widthLog (b : Buffers) : List Event :=
  [⟨b.entry + 244,4,[]⟩,
   ⟨b.entry + 248,4,[]⟩,
   ⟨b.entry + 252,4,[]⟩]

theorem widthScope (e : Loaded load a) :
    Scoped os.profile a.b (widthLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 244) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 248) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 252) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem widthTest (e : Loaded load a) {i n tag pos width stop : Nat}
    (c : Ready a s 244 i n) (lim : reg s 22 = BitVec.ofNat 64 stop)
    (vals : Values s tag pos (pos+width)) (small : width ≤ 2048) :
    ∃ t, Runs a (widthLog a.b) s t ∧ Work os.profile a.b (bytes s.mem) (bytes t.mem) ∧
      Width a t (if width = 0 then 728 else 256) i pos width stop n := by
  have h := c.active
  have test : BitVec.ofNat 64 width = 0#64 ↔ width = 0 :=
    natWord (j := 0) (by omega) (by decide)
  have p := h.atPC
  let u62 := opaa0403f9 s
  have r61 := site61 e p
  have p62 : At a u62 248 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u63 := opcb0400ba u62
  have r62 := site62 e p62
  have p63 : At a u63 252 := by
    refine ⟨?_,p62.live,p62.frame⟩
    change u62.pc + 4 = _
    rw [p62.pc,BitVec.add_assoc]
    rfl
  have q := site63 e p63
  have value : reg u63 26 = BitVec.ofNat 64 width := by
    change reg s 5 - reg s 4 = _
    rw [vals.lastWord,vals.firstWord,spanSubtract]
  have flag : (reg u63 26 == 0#64) = decide (width = 0) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,value,decide_eq_true_eq];exact test
  let dest := a.b.entry + BitVec.ofNat 64 (if width = 0 then 728 else 256)
  let z := {u63 with pc := dest}
  have jump : opb4000efa u63 = z := by
    unfold opb4000efa z dest
    rw [flag,p63.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r61.append (r62.append (q))
  have live : Live a z (if width = 0 then 728 else 256) :=
    ⟨⟨rfl,p.live,p.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩
  exact ⟨z,path,ChangedWithin.refl _ _ _,⟨live,c.base,c.pos,c.stop,c.table⟩,
    lim,vals.firstWord,value,vals.lastWord⟩

end Quic.CertExts.ARM64
