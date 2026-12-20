import Proofs.QuicOnClientHelloRISCV64PositionSites

noncomputable section
namespace Quic.OnClientHello.RISCV64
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
variable {q : Offers} {mark cur : Address} {xs : Wire} {tag : Nat}

theorem ScanAt.afterReg {off next dst : Nat} {v : Address}
    (h : ScanAt l a s off q mark)
    (pc : At (a := a) l (regStep l.actualEntry off s dst v) next)
    (allow : dst ∈ [5,6,7,10,11,12,13,14,15,16,17,19,23,28,29,30,31]) :
    ScanAt l a (regStep l.actualEntry off s dst v) next q mark := by
  have keep {j : Nat} {w : Address} (live : j ∈ [2,9,18,20,21,22,24,25,26]) (val : HasWord s j w) :
      HasWord (regStep l.actualEntry off s dst v) j w := by
    have different : ∀ i ∈ [2,9,18,20,21,22,24,25,26],
        ∀ d ∈ [5,6,7,10,11,12,13,14,15,16,17,19,23,28,29,30,31], xreg i ≠ xreg d := by decide +kernel
    exact val.regKeep (different j live dst allow)
  refine ⟨⟨pc,keep (by decide) h.exit.sp,h.exit.bank⟩,h.outside,h.deferred,keep (by decide) h.conn,
    keep (by decide) h.limit,keep (by decide) h.work,keep (by decide) h.tls,
    keep (by decide) h.base,keep (by decide) h.key,keep (by decide) h.group,
    keep (by decide) h.flags,h.params⟩

def positionTagLog (b : Buffers) : List Event :=
  [⟨address b.entry 462,fetchWidth (address b.entry 462) 462,[]⟩,
   ⟨address b.entry 464,fetchWidth (address b.entry 464) 464,[]⟩]

theorem positionTagScope (e : Loaded l a) : Scoped .linuxRV a.b (positionTagLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 462)
    (by change 462 + _ ≤ 1482;have := (fw 462).2;omega) (fw 462).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 464)
    (by change 464 + _ ≤ 1482;have := (fw 464).2;omega) (fw 464).1 noAccess) ?_
  exact .empty

theorem positionTag (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 462 cur xs q mark) :
    ∃ t, Route engine .linuxRV a.b c ((positionTagLog a.b).map Observation.step) s t ∧
      FieldAt l a t (guardOffset .tag) cur q mark ∧ Span a.b (bytes a t) cur xs := by
  have g := h.scan
  have f := g.exit
  obtain ⟨r0,p1⟩ := one_add e f.pc (lhs := 0) (rhs := 19) (dst := 10) (by decide +kernel)
    (inst462 s (e.controls _ f.pc.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h.cursor rfl
  rw [show (0 : Address) + cur = cur by simp] at r0 p1
  let u := regStep l.actualEntry 462 s 10 cur
  change At (a := a) l u 464 at p1
  have g1 : ScanAt l a u 464 q mark := g.afterReg p1 (by decide)
  obtain ⟨r1,p2⟩ := one_add e p1 (lhs := 0) (rhs := 20) (dst := 11) (by decide +kernel)
    (inst464 u (e.controls _ p1.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl g1.limit rfl
  rw [show (0 : Address) + a.b.stop = a.b.stop by simp] at r1 p2
  let t := regStep l.actualEntry 464 u 11 a.b.stop
  change At (a := a) l t 466 at p2
  have g2 : ScanAt l a t 466 q mark := g1.afterReg p2 (by decide)
  have events : [observe (address l.actualEntry 462) 462 s,observe (address l.actualEntry 464) 464 u] =
      positionTagLog a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append r1.path
  change Path engine .linuxRV a.b [_,_] s t at path
  rw [events] at path
  have reg0 : HasWord u 10 cur := word_set (validReg _ (by decide)) _
  exact ⟨_,.block path (positionTagScope e),⟨g2,reg0.regKeep (by decide),word_set (validReg _ (by decide)) _⟩,
    h.input⟩

end Quic.OnClientHello.RISCV64
