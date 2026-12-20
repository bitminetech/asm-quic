import Proofs.QuicOnClientHelloRISCV64FinishSites
import Proofs.QuicOnClientHelloSessionWrite
import Proofs.QuicOnClientHelloRISCV64ReaderExit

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

def selectionLog (b : Buffers) : List Event :=
  [⟨address b.entry 1398,fetchWidth (address b.entry 1398) 1398,[(.write,b.tls+8,8)]⟩,
   ⟨address b.entry 1402,fetchWidth (address b.entry 1402) 1402,[(.write,b.tls+632,8)]⟩,
   ⟨address b.entry 1406,fetchWidth (address b.entry 1406) 1406,[(.write,b.tls+640,8)]⟩,
   ⟨address b.entry 1410,fetchWidth (address b.entry 1410) 1410,[]⟩]

theorem selectionScope (e : Loaded l a) : Scoped .linuxRV a.b (selectionLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1398)
    (by change 1398 + _ ≤ 1482;have := (fw 1398).2;omega) (fw 1398).1 (singleAccess
      (x := (.write,a.b.tls+8,8))
      (g.writeSession (d := 8) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 1402)
    (by change 1402 + _ ≤ 1482;have := (fw 1402).2;omega) (fw 1402).1 (singleAccess
      (x := (.write,a.b.tls+632,8))
      (g.writeSession (d := 632) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 1406)
    (by change 1406 + _ ≤ 1482;have := (fw 1406).2;omega) (fw 1406).1 (singleAccess
      (x := (.write,a.b.tls+640,8))
      (g.writeSession (d := 640) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 1410)
    (by change 1410 + _ ≤ 1482;have := (fw 1410).2;omega) (fw 1410).1 noAccess) ?_
  exact .empty

theorem publishSelection {origin : RAMMachine} {choice : Selection} (e : Loaded l a)
    (c : Children RAMMachine) (f : ReaderBack l a s 1398 origin) (h : Carried a s choice)
    (status : HasWord s 10 0) :
    ∃ t, Route engine .linuxRV a.b c ((selectionLog a.b).map Observation.step) s t ∧
      Ready (origin := origin) l a t ∧ HasWord t 10 0 ∧
      bytes a t = selectedBytes a.b (bytes a s) choice := by
  have g := e.geometry
  have ok0 : canWrite a.b (a.b.tls+8) 8 ∧ (a.b.tls+8).toNat+8 ≤ 2^64 :=
    ⟨⟨by decide,g.sessionAligned (d := 8) (by decide) (by decide),g.writeSession (d := 8) (by decide)⟩,
      subvalid g.session (g.sessionWord (d := 8) (by decide))⟩
  have base0 : HasWord s 18 a.b.tls := h.tls
  have src0 : HasWord s 24 (groupWord choice) := h.group
  obtain ⟨r0,p1⟩ := one_store8 e f.pc (base := 18) (src := 24)
    (by decide +kernel) (inst1398 s (e.controls _ f.pc.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _
    (a.b.tls+8) base0 src0 8 rfl rfl ok0.1 ok0.1.2.1
  let u := storeStep l.actualEntry 1398 s (a.physical (a.b.tls+8)) 8 ((groupWord choice).setWidth (8*8))
  change At (origin := origin) (a := a) l u 1402 at p1
  have m0 : bytes a u = written (bytes a s) (a.b.tls+8) (groupWord choice) :=
    slot_store (s := s) (off := 1398) e ok0
  have ok1 : canWrite a.b (a.b.tls+632) 8 ∧ (a.b.tls+632).toNat+8 ≤ 2^64 :=
    ⟨⟨by decide,g.sessionAligned (d := 632) (by decide) (by decide),g.writeSession (d := 632) (by decide)⟩,
      subvalid g.session (g.sessionWord (d := 632) (by decide))⟩
  have base1 : HasWord u 18 a.b.tls := base0.storeKeep
  have src1 : HasWord u 22 (keyWord a.b choice) := h.key.storeKeep
  obtain ⟨r1,p2⟩ := one_store8 e p1 (base := 18) (src := 22)
    (by decide +kernel) (inst1402 u (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _
    (a.b.tls+632) base1 src1 632 rfl rfl ok1.1 ok1.1.2.1
  let v := storeStep l.actualEntry 1402 u (a.physical (a.b.tls+632)) 8 ((keyWord a.b choice).setWidth (8*8))
  change At (origin := origin) (a := a) l v 1406 at p2
  have m1 : bytes a v = written (bytes a u) (a.b.tls+632) (keyWord a.b choice) :=
    slot_store (s := u) (off := 1402) e ok1
  have ok2 : canWrite a.b (a.b.tls+640) 8 ∧ (a.b.tls+640).toNat+8 ≤ 2^64 :=
    ⟨⟨by decide,g.sessionAligned (d := 640) (by decide) (by decide),g.writeSession (d := 640) (by decide)⟩,
      subvalid g.session (g.sessionWord (d := 640) (by decide))⟩
  have base2 : HasWord v 18 a.b.tls := base1.storeKeep
  have src2 : HasWord v 23 (lengthWord choice) := h.length.storeKeep.storeKeep
  obtain ⟨r2,p3⟩ := one_store8 e p2 (base := 18) (src := 23)
    (by decide +kernel) (inst1406 v (e.controls _ p2.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _
    (a.b.tls+640) base2 src2 640 rfl rfl ok2.1 ok2.1.2.1
  let w := storeStep l.actualEntry 1406 v (a.physical (a.b.tls+640)) 8 ((lengthWord choice).setWidth (8*8))
  change At (origin := origin) (a := a) l w 1410 at p3
  have m2 : bytes a w = written (bytes a v) (a.b.tls+640) (lengthWord choice) :=
    slot_store (s := v) (off := 1406) e ok2
  obtain ⟨r3,finish⟩ := one_jal e p3 (dest := 1450) (by decide +kernel)
    (inst1410 w (e.controls _ p3.frame).2.1) 40 rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have mem : bytes a w = selectedBytes a.b (bytes a s) choice := by
    rw [m2,m1,m0];rfl
  have bank := f.bank.selected (g := g) (eq := mem) (by
    intro i v mem
    simp only [saved,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;>
      decide)
  have events : [observe (address l.actualEntry 1398) 1398 s,
      observe (address l.actualEntry 1402) 1402 u,
      observe (address l.actualEntry 1406) 1406 v,
      observe (address l.actualEntry 1410) 1410 w] = selectionLog a.b := by
    have eq0 : reg s .x18 + 8 = a.b.tls + 8 := by
      change s.regs.get? .x18 = some a.b.tls at base0
      simp only [reg,base0,Option.getD_some]
    have eq1 : reg u .x18 + 632 = a.b.tls + 632 := by
      change u.regs.get? .x18 = some a.b.tls at base1
      simp only [reg,base1,Option.getD_some]
    have eq2 : reg v .x18 + 640 = a.b.tls + 640 := by
      change v.regs.get? .x18 = some a.b.tls at base2
      simp only [reg,base2,Option.getD_some]
    unfold selectionLog
    rw [e.located.entry,← eq0,← eq1,← eq2];rfl
  have path := r0.path.append (r1.path.append (r2.path.append (r3.path)))
  change Path engine .linuxRV a.b [_,_,_,_] s _ at path
  rw [events] at path
  have sp1 : HasWord u 2 (a.b.fp .linuxRV) := f.sp.storeKeep
  have sp2 : HasWord v 2 (a.b.fp .linuxRV) := sp1.storeKeep
  have sp3 : HasWord w 2 (a.b.fp .linuxRV) := sp2.storeKeep
  have res1 : HasWord u 10 0 := status.storeKeep
  have res2 : HasWord v 10 0 := res1.storeKeep
  have res3 : HasWord w 10 0 := res2.storeKeep
  exact ⟨_,.block path (selectionScope e),⟨finish,sp3.jump,bank⟩,res3.jump,mem⟩

end Quic.OnClientHello.RISCV64
