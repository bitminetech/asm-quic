import Proofs.QuicCertExtsARM64SaveByte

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



variable {d : Target} {i start : Nat} {critical : Bool}
variable {x y z : UInt8}

structure Triple (a : Invocation os) (s : State) (d : Target) (i : Nat) (x y z : UInt8) : Prop where
  ready : Ready a s 660 i (d.count+1)
  limit : reg s 22 = BitVec.ofNat 64 d.stop
  widthWord : reg s 26 = 3#64
  first : reg s 10 = x.toBitVec.setWidth 64
  second : reg s 11 = y.toBitVec.setWidth 64
  third : reg s 12 = z.toBitVec.setWidth 64

def takeThreeLog (b : Buffers) (d : Target) : List Event :=
  [⟨b.entry + 644,4,[]⟩,
   ⟨b.entry + 648,4,[(.read,inputAt b (d.pos+0),1)]⟩,
   ⟨b.entry + 652,4,[(.read,inputAt b (d.pos+1),1)]⟩,
   ⟨b.entry + 656,4,[(.read,inputAt b (d.pos+2),1)]⟩]

theorem takeThreeScope (e : Loaded load a) {d : Target} (fit : d.pos+3 ≤ a.b.extent) :
    Scoped os.profile a.b (takeThreeLog a.b d) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 644) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 648) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,inputAt a.b (d.pos+0),1) from .inr (.inl (g.windowRead (i := d.pos+0) (by omega)))))) ?_
  refine Scoped.cons (g.observed (d := 652) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,inputAt a.b (d.pos+1),1) from .inr (.inl (g.windowRead (i := d.pos+1) (by omega)))))) ?_
  refine Scoped.cons (g.observed (d := 656) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,inputAt a.b (d.pos+2),1) from .inr (.inl (g.windowRead (i := d.pos+2) (by omega)))))) ?_
  exact Scoped.empty

theorem takeThree (e : Loaded load a) (c : Posted a s 644 d i start critical)
    (size : d.width = 3) (data : Series a.b (original a) d.pos [x,y,z]) :
    ∃ t, Runs a (takeThreeLog a.b d) s t ∧ bytes t.mem = bytes s.mem ∧ Triple a t d i x y z := by
  have h := c.ready.active
  have b := c.ready
  have wd := c.widthWord
  rw [size] at wd
  have v0 : Sample a.b (original a) (d.pos+0) x := data.point 0 (by simp)
  have v1 : Sample a.b (original a) (d.pos+1) y := data.point 1 (by simp)
  have v2 : Sample a.b (original a) (d.pos+2) z := data.point 2 (by simp)
  have p := h.atPC
  let u162 := op8b190269 s
  have r161 := site161 e p
  have p162 : At a u162 648 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have ptr : reg u162 9 = inputAt a.b d.pos := by
    change reg s 19 + reg s 25 = _
    rw [b.base,c.first];rfl
  have ptr0 : reg u162 9 = inputAt a.b (d.pos+0) := ptr
  let u163 := op3940012a u162
  have r162 := site162 e p162 (by rw [ptr0];exact Framed.read e p162.frame _ _ (.inr (.inl (e.geometry.windowRead v0.fits))))
  have p163 : At a u163 652 := by
    refine ⟨?_,p162.live,p162.frame⟩
    change u162.pc + 4 = _
    rw [p162.pc,BitVec.add_assoc]
    rfl
  have ptr1 : reg u163 9+1 = inputAt a.b (d.pos+1) := by
    have eq : reg u163 9 = inputAt a.b d.pos := ptr
    rw [eq];exact byteOffset _ _ 1
  let u164 := op3940052b u163
  have r163 := site163 e p163 (by rw [ptr1];exact Framed.read e p163.frame _ _ (.inr (.inl (e.geometry.windowRead v1.fits))))
  have p164 : At a u164 656 := by
    refine ⟨?_,p163.live,p163.frame⟩
    change u163.pc + 4 = _
    rw [p163.pc,BitVec.add_assoc]
    rfl
  have ptr2 : reg u164 9+2 = inputAt a.b (d.pos+2) := by
    have eq : reg u164 9 = inputAt a.b d.pos := ptr
    rw [eq];exact byteOffset _ _ 2
  let u165 := op3940092c u164
  have r164 := site164 e p164 (by rw [ptr2];exact Framed.read e p164.frame _ _ (.inr (.inl (e.geometry.windowRead v2.fits))))
  have p165 : At a u165 660 := by
    refine ⟨?_,p164.live,p164.frame⟩
    change u164.pc + 4 = _
    rw [p164.pc,BitVec.add_assoc]
    rfl
  have path := r161.append (r162.append (r163.append (r164)))
  simp only [observe,ptr0,ptr1,ptr2,List.cons_append,List.nil_append] at path
  have live : Live a u165 660 := ⟨p165,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩
  refine ⟨u165,path,rfl,⟨live,b.base,b.pos,b.stop,b.table⟩,c.limit,wd,?_,?_,?_⟩
  · change (u162.mem.read8 (reg u162 9)).setWidth 64 = _
    rw [ptr0,sourceByte (s := u162) e v0 h.bank]
  · change (u163.mem.read8 (reg u163 9+1)).setWidth 64 = _
    rw [ptr1,sourceByte (s := u163) e v1 h.bank]
  · change (u164.mem.read8 (reg u164 9+2)).setWidth 64 = _
    rw [ptr2,sourceByte (s := u164) e v2 h.bank]

end Quic.CertExts.ARM64
