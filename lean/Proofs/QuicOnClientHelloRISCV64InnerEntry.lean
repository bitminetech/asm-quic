import Proofs.QuicOnClientHelloRISCV64InnerEntrySites

noncomputable section
namespace Quic.OnClientHello.RISCV64.Inner
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)
open Quic.OnEE (word_read malformed)
variable {q : Offers} {mark cur last : Address} {xs ys : Wire} {hi lo : UInt8} {n : Nat}

def versionSizeLog (b : Buffers) : List Event :=
  [⟨address b.entry 638,fetchWidth (address b.entry 638) 638,[]⟩,
   ⟨address b.entry 640,fetchWidth (address b.entry 640) 640,[]⟩]

theorem versionSizeScope (e : Loaded l a) : Scoped .linuxRV a.b (versionSizeLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 638)
    (by change 638 + _ ≤ 1482;have := (fw 638).2;omega) (fw 638).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 640)
    (by change 640 + _ ≤ 1482;have := (fw 640).2;omega) (fw 640).1 noAccess) ?_
  exact .empty

theorem guardVersionSize (e : Loaded l a) (c : Children RAMMachine)
    (h : PayloadAt l a s 638 cur xs ys q mark 43) :
    ∃ t, Route engine .linuxRV a.b c ((versionSizeLog a.b).map Observation.step) s t ∧
      FieldAt l a t (if xs = [] then 1412 else 644) cur (endOf cur xs) q mark ∧
      Window a.b (bytes a t) cur (endOf cur xs) xs ys ∧
      HasWord t 19 (endOf cur xs) := by
  have g := h.loop.scan
  have tail : Window a.b (bytes a s) cur (endOf cur xs) xs ys :=
    ⟨h.input,h.input.endOf_nat.symm⟩
  have p0 := g.exit.pc
  obtain ⟨r1,p2⟩ := one_add e p0 (lhs := 0) (rhs := 19) (dst := 11) (by decide +kernel)
    (inst638 s (e.controls _ p0.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl
    h.loop.cursor rfl
  rw [show (0 : Address) + (endOf cur xs) = (endOf cur xs) by simp] at r1 p2
  let v := regStep l.actualEntry 638 s 11 (endOf cur xs)
  change At (a := a) l v 640 at p2
  have stop : HasWord v 11 (endOf cur xs) := word_set (validReg _ (by decide)) _
  have w10 : HasWord v 10 cur := h.start.regKeep (by decide)
  have cmp := one_branch e p2 (lhs := 10) (rhs := 11) (target := 1412)
    (by decide +kernel) (inst640 v (e.controls _ p2.frame).2.2) .ge 772 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) w10 stop rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 638) 638 s,
      observe (address l.actualEntry 640) 640 v] = versionSizeLog a.b := by rw [← e.located.entry];rfl
  have path := r1.path.append cmp.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (versionSizeScope e)
  have ready : ScanAt l a v 640 q mark := g.afterReg p2 (by decide)
  have kept : HasWord v 19 (endOf cur xs) := h.loop.cursor.regKeep (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,tail.done] at cmp run
  by_cases done : xs = []
  · simp only [if_pos done] at cmp run ⊢
    exact ⟨_,run,⟨ready.jump cmp.2,w10.jump,stop.jump⟩,tail,kept.jump⟩
  · simp only [if_neg done] at cmp run ⊢
    exact ⟨_,run,⟨ready.skip cmp.2,w10.skip,stop.skip⟩,tail,kept.skip⟩

def groupsSizeLog (b : Buffers) : List Event :=
  [⟨address b.entry 760,fetchWidth (address b.entry 760) 760,[]⟩]

theorem groupsSizeScope (e : Loaded l a) : Scoped .linuxRV a.b (groupsSizeLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 760)
    (by change 760 + _ ≤ 1482;have := (fw 760).2;omega) (fw 760).1 noAccess) ?_
  exact .empty

theorem groupsSize (e : Loaded l a) (c : Children RAMMachine)
    (h : PayloadAt l a s 760 cur xs ys q mark 10) :
    ∃ t, Route engine .linuxRV a.b c ((groupsSizeLog a.b).map Observation.step) s t ∧
      FieldAt l a t (guardOffset .groups) cur (endOf cur xs) q mark ∧
      Window a.b (bytes a t) cur (endOf cur xs) xs ys ∧
      HasWord t 19 (endOf cur xs) := by
  have g := h.loop.scan
  have f := g.exit
  obtain ⟨r,p1⟩ := one_add e f.pc (lhs := 0) (rhs := 19) (dst := 11) (by decide +kernel)
    (inst760 s (e.controls _ f.pc.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h.loop.cursor rfl
  rw [show (0 : Address) + (endOf cur xs) = endOf cur xs by simp] at r p1
  let t := regStep l.actualEntry 760 s 11 (endOf cur xs)
  change At (a := a) l t 762 at p1
  have path : Path engine .linuxRV a.b (groupsSizeLog a.b) s t := by
    unfold groupsSizeLog;rw [e.located.entry];exact r.path
  exact ⟨t,.block path (groupsSizeScope e),⟨g.afterReg p1 (by decide),h.start.regKeep (by decide),
    word_set (validReg _ (by decide)) _⟩,⟨h.input,h.input.endOf_nat.symm⟩,h.loop.cursor.regKeep (by decide)⟩

def sharesSizeLog (b : Buffers) : List Event :=
  [⟨address b.entry 906,fetchWidth (address b.entry 906) 906,[]⟩]

theorem sharesSizeScope (e : Loaded l a) : Scoped .linuxRV a.b (sharesSizeLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 906)
    (by change 906 + _ ≤ 1482;have := (fw 906).2;omega) (fw 906).1 noAccess) ?_
  exact .empty

theorem sharesSize (e : Loaded l a) (c : Children RAMMachine)
    (h : PayloadAt l a s 906 cur xs ys q mark 51) :
    ∃ t, Route engine .linuxRV a.b c ((sharesSizeLog a.b).map Observation.step) s t ∧
      FieldAt l a t (guardOffset .shares) cur (endOf cur xs) q mark ∧
      Window a.b (bytes a t) cur (endOf cur xs) xs ys ∧
      HasWord t 19 (endOf cur xs) := by
  have g := h.loop.scan
  have f := g.exit
  obtain ⟨r,p1⟩ := one_add e f.pc (lhs := 0) (rhs := 19) (dst := 11) (by decide +kernel)
    (inst906 s (e.controls _ f.pc.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h.loop.cursor rfl
  rw [show (0 : Address) + (endOf cur xs) = endOf cur xs by simp] at r p1
  let t := regStep l.actualEntry 906 s 11 (endOf cur xs)
  change At (a := a) l t 908 at p1
  have path : Path engine .linuxRV a.b (sharesSizeLog a.b) s t := by
    unfold sharesSizeLog;rw [e.located.entry];exact r.path
  exact ⟨t,.block path (sharesSizeScope e),⟨g.afterReg p1 (by decide),h.start.regKeep (by decide),
    word_set (validReg _ (by decide)) _⟩,⟨h.input,h.input.endOf_nat.symm⟩,h.loop.cursor.regKeep (by decide)⟩

end Quic.OnClientHello.RISCV64.Inner
