import Proofs.QuicOnClientHelloRISCV64Selected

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
variable {q : Offers} {mark cur : Address} {payload xs : Wire}

def retryTestLog (b : Buffers) : List Event :=
  [⟨address b.entry 1364,fetchWidth (address b.entry 1364) 1364,[(.read,b.tls+16,8)]⟩,
   ⟨address b.entry 1368,fetchWidth (address b.entry 1368) 1368,[]⟩]

theorem retryTestScope (e : Loaded l a) : Scoped .linuxRV a.b (retryTestLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1364)
    (by change 1364 + _ ≤ 1482;have := (fw 1364).2;omega) (fw 1364).1 (singleAccess (x := (.read,a.b.tls+16,8))
      (show reads .linuxRV a.b (a.b.tls+16) 8 from
        .inr (.inr (.inr (.inr (g.sessionWord (d := 16) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 1368)
    (by change 1368 + _ ≤ 1482;have := (fw 1368).2;omega) (fw 1368).1 noAccess) ?_
  exact .empty

theorem retryTest (e : Loaded l a) (c : Children RAMMachine)
    (h : FlagsAt l a s 1364 q mark) :
    ∃ t, Route engine .linuxRV a.b c ((retryTestLog a.b).map Observation.step) s t ∧
      FlagsAt l a t (if sentRetry a.b (bytes a a.initial) then 1418 else 1370) q mark := by
  have g := h.scan
  have f := g.exit
  have fit := e.geometry.sessionWord (d := 16) (by decide)
  have valid := subvalid e.geometry.session fit
  rw [g.outside.retry e.geometry]
  let value := wordAt (bytes a s) (a.b.tls+16)
  have data : mappedBytes (mapping a s) (a.b.tls+16) 8 = value :=
    mappedWord (a := a) (s := s) valid rfl
  obtain ⟨r0,p1⟩ := one_load8 e f.pc (src := 18) (dst := 10) (by decide +kernel)
    (inst1364 s (e.controls _ f.pc.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ g.tls 16 rfl
    (a.b.tls+16) rfl
    ⟨by decide,e.geometry.sessionAligned (d := 16) (by decide) (by decide),.inr (.inr (.inr (.inr fit)))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [data] at r0 p1
  let u := regStep l.actualEntry 1364 s 10 value
  change At (a := a) l u 1368 at p1
  have g1 : ScanAt l a u 1368 q mark := g.afterReg p1 (by decide)
  have bit : HasWord u 10 value := word_set (validReg _ (by decide)) _
  have br := one_branch e p1 (lhs := 10) (rhs := 0) (target := 1418)
    (by decide +kernel) (inst1368 u (e.controls _ p1.frame).2.1) .ne 50 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) bit rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have tls : reg s .x18 = a.b.tls := by
    have val : s.regs.get? .x18 = some a.b.tls := g.tls
    simp [reg,val]
  have events : [observe (address l.actualEntry 1364) 1364 s,observe (address l.actualEntry 1368) 1368 u] =
      retryTestLog a.b := by rw [← e.located.entry,retryTestLog,← tls];rfl
  have path := r0.path.append br.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (retryTestScope e)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,bne_iff_ne] at br run ⊢
  by_cases yes : value ≠ 0
  · rw [if_pos yes] at run ⊢
    simp only [if_pos yes] at br
    exact ⟨_,run,⟨g1.jump br.2⟩⟩
  · rw [if_neg yes] at run ⊢
    simp only [if_neg yes] at br
    exact ⟨_,run,⟨g1.skip br.2⟩⟩

end Quic.OnClientHello.RISCV64
