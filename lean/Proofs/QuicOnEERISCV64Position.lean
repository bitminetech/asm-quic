import Proofs.QuicOnEERISCV64PositionSites

noncomputable section
namespace Quic.OnEE.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnEE.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)
variable {q : Pending} {mark cur : Address} {xs : Wire} {tag : Nat}

theorem ScanAt.afterReg {off next dst : Nat} {v : Address}
    (h : ScanAt l a s off q mark)
    (pc : At (a := a) l (regStep l.actualEntry off s dst v) next)
    (allow : dst ∈ [5,6,7,10,11,12,13,14,15,16,17,19,22,23,28,29,30,31]) :
    ScanAt l a (regStep l.actualEntry off s dst v) next q mark := by
  have keep {j : Nat} {w : Address} (live : j ∈ [2,9,18,20,21,24,26]) (val : HasWord s j w) :
      HasWord (regStep l.actualEntry off s dst v) j w := by
    have different : ∀ i ∈ [2,9,18,20,21,24,26],
        ∀ d ∈ [5,6,7,10,11,12,13,14,15,16,17,19,22,23,28,29,30,31], xreg i ≠ xreg d := by decide +kernel
    exact val.regKeep (different j live dst allow)
  refine ⟨⟨pc,keep (by decide) h.exit.sp,h.exit.bank⟩,h.outside,h.deferred,keep (by decide) h.conn,
    keep (by decide) h.limit,keep (by decide) h.work,keep (by decide) h.flags,?_⟩
  intro data eq
  obtain ⟨lo,hi⟩ := h.params data eq
  exact ⟨keep (by decide) lo,keep (by decide) hi⟩

def positionTagLog (b : Buffers) : List Event :=
  [⟨address b.entry 100,fetchWidth (address b.entry 100) 100,[]⟩,
   ⟨address b.entry 102,fetchWidth (address b.entry 102) 102,[]⟩]

theorem positionTagScope (e : Loaded l a) : Scoped .linuxRV a.b (positionTagLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 100)
    (by change 100 + _ ≤ 388;have := (fw 100).2;omega) (fw 100).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 102)
    (by change 102 + _ ≤ 388;have := (fw 102).2;omega) (fw 102).1 noAccess) ?_
  exact .empty

theorem positionTag (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 100 cur xs q mark) :
    ∃ t, Route engine .linuxRV a.b c ((positionTagLog a.b).map Observation.step) s t ∧
      FieldAt l a t (guardOffset .tag) cur q mark ∧ Span a.b (bytes a t) cur xs := by
  have g := h.scan
  have f := g.exit
  obtain ⟨r0,p1⟩ := one_add e f.pc (lhs := 0) (rhs := 19) (dst := 10) (by decide +kernel)
    (inst100 s (e.controls _ f.pc.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h.cursor rfl
  rw [show (0 : Address) + cur = cur by simp] at r0 p1
  let u := regStep l.actualEntry 100 s 10 cur
  change At (a := a) l u 102 at p1
  have g1 : ScanAt l a u 102 q mark := g.afterReg p1 (by decide)
  obtain ⟨r1,p2⟩ := one_add e p1 (lhs := 0) (rhs := 20) (dst := 11) (by decide +kernel)
    (inst102 u (e.controls _ p1.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl g1.limit rfl
  rw [show (0 : Address) + a.b.stop = a.b.stop by simp] at r1 p2
  let t := regStep l.actualEntry 102 u 11 a.b.stop
  change At (a := a) l t 104 at p2
  have g2 : ScanAt l a t 104 q mark := g1.afterReg p2 (by decide)
  have events : [observe (address l.actualEntry 100) 100 s,observe (address l.actualEntry 102) 102 u] =
      positionTagLog a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append r1.path
  change Path engine .linuxRV a.b [_,_] s t at path
  rw [events] at path
  have reg0 : HasWord u 10 cur := word_set (validReg _ (by decide)) _
  exact ⟨_,.block path (positionTagScope e),⟨g2,reg0.regKeep (by decide),word_set (validReg _ (by decide)) _⟩,
    h.input⟩

def positionLengthLog (b : Buffers) : List Event :=
  [⟨address b.entry 156,fetchWidth (address b.entry 156) 156,[]⟩,
   ⟨address b.entry 158,fetchWidth (address b.entry 158) 158,[]⟩]

theorem positionLengthScope (e : Loaded l a) : Scoped .linuxRV a.b (positionLengthLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 156)
    (by change 156 + _ ≤ 388;have := (fw 156).2;omega) (fw 156).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 158)
    (by change 158 + _ ≤ 388;have := (fw 158).2;omega) (fw 158).1 noAccess) ?_
  exact .empty

theorem positionLength (e : Loaded l a) (c : Children RAMMachine)
    (h : ValueAt l a s 156 cur xs q mark tag) :
    ∃ t, Route engine .linuxRV a.b c ((positionLengthLog a.b).map Observation.step) s t ∧
      FieldAt l a t (guardOffset .length) cur q mark ∧ Span a.b (bytes a t) cur xs ∧
      TagAt t tag := by
  have g := h.scan
  have f := g.exit
  obtain ⟨r0,p1⟩ := one_add e f.pc (lhs := 0) (rhs := 11) (dst := 22) (by decide +kernel)
    (inst156 s (e.controls _ f.pc.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h.value rfl
  rw [show (0 : Address) + BitVec.ofNat 64 tag = BitVec.ofNat 64 tag by simp] at r0 p1
  let u := regStep l.actualEntry 156 s 22 (BitVec.ofNat 64 tag)
  change At (a := a) l u 158 at p1
  have g1 : ScanAt l a u 158 q mark := g.afterReg p1 (by decide)
  obtain ⟨r1,p2⟩ := one_add e p1 (lhs := 0) (rhs := 20) (dst := 11) (by decide +kernel)
    (inst158 u (e.controls _ p1.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl g1.limit rfl
  rw [show (0 : Address) + a.b.stop = a.b.stop by simp] at r1 p2
  let t := regStep l.actualEntry 158 u 11 a.b.stop
  change At (a := a) l t 160 at p2
  have g2 : ScanAt l a t 160 q mark := g1.afterReg p2 (by decide)
  have events : [observe (address l.actualEntry 156) 156 s,observe (address l.actualEntry 158) 158 u] =
      positionLengthLog a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append r1.path
  change Path engine .linuxRV a.b [_,_] s t at path
  rw [events] at path
  have reg0 : HasWord u 22 (BitVec.ofNat 64 tag) := word_set (validReg _ (by decide)) _
  have next : HasWord u 10 cur := h.next.regKeep (by decide)
  exact ⟨_,.block path (positionLengthScope e),⟨g2,next.regKeep (by decide),word_set (validReg _ (by decide)) _⟩,
    h.input,reg0.regKeep (by decide)⟩

end Quic.OnEE.RISCV64
