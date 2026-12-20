import Proofs.QuicOnClientHelloRISCV64FitPayload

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
variable {q : Offers} {mark cur : Address} {payload xs : Wire} {tag : Nat}

def payloadAdvanceLog (b : Buffers) : List Event :=
  [⟨address b.entry 586,fetchWidth (address b.entry 586) 586,[]⟩,
   ⟨address b.entry 590,fetchWidth (address b.entry 590) 590,[]⟩]

theorem payloadAdvanceScope (e : Loaded l a) : Scoped .linuxRV a.b (payloadAdvanceLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 586)
    (by change 586 + _ ≤ 1482;have := (fw 586).2;omega) (fw 586).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 590)
    (by change 590 + _ ≤ 1482;have := (fw 590).2;omega) (fw 590).1 noAccess) ?_
  exact .empty

structure PayloadAt (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (off : Nat) (cur : Address) (payload xs : Wire)
    (q : Offers) (mark : Address) (tag : Nat) : Prop where
  loop : LoopAt l a s off (endOf cur payload) xs q mark
  input : Span a.b (bytes a s) cur (payload ++ xs)
  start : HasWord s 10 cur
  last : HasWord s 5 (endOf cur payload)
  size : HasWord s 11 (BitVec.ofNat 64 payload.length)
  key : TagAt a s tag
  bound : payload.length < 65536

theorem advancePayload (e : Loaded l a) (c : Children RAMMachine)
    (h : ValueAt l a s 586 cur (payload ++ xs) q mark payload.length)
    (key : TagAt a s tag) :
    ∃ t, Route engine .linuxRV a.b c ((payloadAdvanceLog a.b).map Observation.step) s t ∧
      PayloadAt l a t 592 cur payload xs q mark tag := by
  have g := h.scan
  have f := g.exit
  obtain ⟨r0,p1⟩ := one_add e f.pc (lhs := 10) (rhs := 11) (dst := 5) (by decide +kernel)
    (inst586 s (e.controls _ f.pc.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h.next h.value rfl
  let u := regStep l.actualEntry 586 s 5 (endOf cur payload)
  change At (a := a) l u 590 at p1
  have g1 : ScanAt l a u 590 q mark := g.afterReg p1 (by decide)
  have last : HasWord u 5 (endOf cur payload) := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_add e p1 (lhs := 0) (rhs := 5) (dst := 19) (by decide +kernel)
    (inst590 u (e.controls _ p1.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall]) 0 _ rfl last rfl
  rw [show (0 : Address) + endOf cur payload = endOf cur payload by simp] at r1 p2
  let t := regStep l.actualEntry 590 u 19 (endOf cur payload)
  change At (a := a) l t 592 at p2
  have g2 : ScanAt l a t 592 q mark := g1.afterReg p2 (by decide)
  have events : [observe (address l.actualEntry 586) 586 s,observe (address l.actualEntry 590) 590 u] =
      payloadAdvanceLog a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append r1.path
  change Path engine .linuxRV a.b [_,_] s t at path
  rw [events] at path
  have start : HasWord u 10 cur := h.next.regKeep (by decide)
  have len : HasWord u 11 (BitVec.ofNat 64 payload.length) := h.value.regKeep (by decide)
  exact ⟨t,.block path (payloadAdvanceScope e),⟨g2,h.input.advance,word_set (validReg _ (by decide)) _⟩,
    h.input,start.regKeep (by decide),last.regKeep (by decide),len.regKeep (by decide),
    key,h.bound⟩

end Quic.OnClientHello.RISCV64
