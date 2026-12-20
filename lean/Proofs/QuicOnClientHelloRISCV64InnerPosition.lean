import Proofs.QuicOnClientHelloRISCV64InnerTest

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

def versionsPositionLog (b : Buffers) : List Event :=
  [⟨address b.entry 690,fetchWidth (address b.entry 690) 690,[]⟩]

theorem versionsPositionScope (e : Loaded l a) : Scoped .linuxRV a.b (versionsPositionLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 690)
    (by change 690 + _ ≤ 1482;have := (fw 690).2;omega) (fw 690).1 noAccess) ?_
  exact .empty

theorem versionsPosition (e : Loaded l a) (c : Children RAMMachine)
    (h : EntriesAt l a s 690 cur last xs ys q mark) :
    ∃ t, Route engine .linuxRV a.b c ((versionsPositionLog a.b).map Observation.step) s t ∧
      FieldAt l a t 692 cur last q mark ∧
      EntriesAt l a t 692 cur last xs ys q mark := by
  have g := h.scan
  have f := g.exit
  obtain ⟨run,pc⟩ := one_add e f.pc (lhs := 0) (rhs := 23) (dst := 11) (by decide +kernel)
    (inst690 s (e.controls _ f.pc.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h.endPtr rfl
  rw [show (0 : Address) + last = last by simp] at run pc
  let t := regStep l.actualEntry 690 s 11 last
  change At (a := a) l t 692 at pc
  have live : ScanAt l a t 692 q mark := g.afterReg pc (by decide)
  have events : [observe (address l.actualEntry 690) 690 s] =
      versionsPositionLog a.b := by rw [← e.located.entry];rfl
  have path := run.path
  rw [events] at path
  exact ⟨_,.block path (versionsPositionScope e),⟨live,h.next.regKeep (by decide),word_set (validReg _ (by decide)) _⟩,
    live,h.input,h.next.regKeep (by decide),h.limit.regKeep (by decide),h.endPtr.regKeep (by decide)⟩

def groupsPositionLog (b : Buffers) : List Event :=
  [⟨address b.entry 828,fetchWidth (address b.entry 828) 828,[]⟩]

theorem groupsPositionScope (e : Loaded l a) : Scoped .linuxRV a.b (groupsPositionLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 828)
    (by change 828 + _ ≤ 1482;have := (fw 828).2;omega) (fw 828).1 noAccess) ?_
  exact .empty

theorem groupsPosition (e : Loaded l a) (c : Children RAMMachine)
    (h : EntriesAt l a s 828 cur last xs ys q mark) :
    ∃ t, Route engine .linuxRV a.b c ((groupsPositionLog a.b).map Observation.step) s t ∧
      FieldAt l a t 830 cur last q mark ∧
      EntriesAt l a t 830 cur last xs ys q mark := by
  have g := h.scan
  have f := g.exit
  obtain ⟨run,pc⟩ := one_add e f.pc (lhs := 0) (rhs := 23) (dst := 11) (by decide +kernel)
    (inst828 s (e.controls _ f.pc.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h.endPtr rfl
  rw [show (0 : Address) + last = last by simp] at run pc
  let t := regStep l.actualEntry 828 s 11 last
  change At (a := a) l t 830 at pc
  have live : ScanAt l a t 830 q mark := g.afterReg pc (by decide)
  have events : [observe (address l.actualEntry 828) 828 s] =
      groupsPositionLog a.b := by rw [← e.located.entry];rfl
  have path := run.path
  rw [events] at path
  exact ⟨_,.block path (groupsPositionScope e),⟨live,h.next.regKeep (by decide),word_set (validReg _ (by decide)) _⟩,
    live,h.input,h.next.regKeep (by decide),h.limit.regKeep (by decide),h.endPtr.regKeep (by decide)⟩

def sharesPositionLog (b : Buffers) : List Event :=
  [⟨address b.entry 974,fetchWidth (address b.entry 974) 974,[]⟩]

theorem sharesPositionScope (e : Loaded l a) : Scoped .linuxRV a.b (sharesPositionLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 974)
    (by change 974 + _ ≤ 1482;have := (fw 974).2;omega) (fw 974).1 noAccess) ?_
  exact .empty

theorem sharesPosition (e : Loaded l a) (c : Children RAMMachine)
    (h : EntriesAt l a s 974 cur last xs ys q mark) :
    ∃ t, Route engine .linuxRV a.b c ((sharesPositionLog a.b).map Observation.step) s t ∧
      FieldAt l a t 976 cur last q mark ∧
      EntriesAt l a t 976 cur last xs ys q mark := by
  have g := h.scan
  have f := g.exit
  obtain ⟨run,pc⟩ := one_add e f.pc (lhs := 0) (rhs := 23) (dst := 11) (by decide +kernel)
    (inst974 s (e.controls _ f.pc.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h.endPtr rfl
  rw [show (0 : Address) + last = last by simp] at run pc
  let t := regStep l.actualEntry 974 s 11 last
  change At (a := a) l t 976 at pc
  have live : ScanAt l a t 976 q mark := g.afterReg pc (by decide)
  have events : [observe (address l.actualEntry 974) 974 s] =
      sharesPositionLog a.b := by rw [← e.located.entry];rfl
  have path := run.path
  rw [events] at path
  exact ⟨_,.block path (sharesPositionScope e),⟨live,h.next.regKeep (by decide),word_set (validReg _ (by decide)) _⟩,
    live,h.input,h.next.regKeep (by decide),h.limit.regKeep (by decide),h.endPtr.regKeep (by decide)⟩

end Quic.OnClientHello.RISCV64.Inner
