import Proofs.QuicOnClientHelloRISCV64InnerCompare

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

def versionMarkLog (b : Buffers) : List Event :=
  [⟨address b.entry 754,fetchWidth (address b.entry 754) 754,[]⟩,
   ⟨address b.entry 758,fetchWidth (address b.entry 758) 758,[]⟩]

theorem versionMarkScope (e : Loaded l a) : Scoped .linuxRV a.b (versionMarkLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 754)
    (by change 754 + _ ≤ 1482;have := (fw 754).2;omega) (fw 754).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 758)
    (by change 758 + _ ≤ 1482;have := (fw 758).2;omega) (fw 758).1 noAccess) ?_
  exact .empty

theorem versionMark (e : Loaded l a) (c : Children RAMMachine)
    (h : ElementAt l a s 754 cur last xs ys q mark n) :
    ∃ t, Route engine .linuxRV a.b c ((versionMarkLog a.b).map Observation.step) s t ∧
      ElementAt l a t 686 cur last xs ys {q with tls13 := true} mark n := by
  have v := h.val.scan
  have f := v.exit
  have p0 := f.pc
  obtain ⟨r0,p1⟩ := one_ori e p0 (src := 21) (dst := 21)
    (by decide +kernel) (inst754 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall]) _ v.flags 1 rfl
  let u := regStep l.actualEntry 754 s 21 (indicators q ||| 1)
  change At (a := a) l u 758 at p1
  obtain ⟨r1,p2⟩ := one_jal e p1 (dest := 686) (by decide +kernel)
    (inst758 u (e.controls _ p1.frame).2.1) (-72) rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 754) 754 s,observe (address l.actualEntry 758) 758 u] =
      versionMarkLog a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append r1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have live : ScanAt l a u 758 {q with tls13 := true} mark := by
    have flags : HasWord u 21 (indicators {q with tls13 := true}) := by
      rw [OfferList.versionFlag]
      exact word_set (validReg _ (by decide)) _
    exact ⟨⟨p1,f.sp.regKeep (by decide),f.bank⟩,v.outside,v.deferred,v.conn.regKeep (by decide),
      v.limit.regKeep (by decide),v.work.regKeep (by decide),v.tls.regKeep (by decide),
      v.base.regKeep (by decide),v.key.regKeep (by decide),v.group.regKeep (by decide),flags,v.params⟩
  have w10 : HasWord u 10 cur := h.val.next.regKeep (by decide)
  have w11 : HasWord u 11 (BitVec.ofNat 64 n) := h.val.value.regKeep (by decide)
  have w19 : HasWord u 19 last := h.val.limit.regKeep (by decide)
  have w23 : HasWord u 23 last := h.endPtr.regKeep (by decide)
  exact ⟨_,.block path (versionMarkScope e),⟨live.jump p2,h.val.input,w10.jump,w11.jump,h.val.bound,w19.jump⟩,w23.jump⟩

def firstGroupMarkLog (b : Buffers) : List Event :=
  [⟨address b.entry 890,fetchWidth (address b.entry 890) 890,[]⟩]

theorem firstGroupMarkScope (e : Loaded l a) : Scoped .linuxRV a.b (firstGroupMarkLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 890)
    (by change 890 + _ ≤ 1482;have := (fw 890).2;omega) (fw 890).1 noAccess) ?_
  exact .empty

theorem firstGroupMark (e : Loaded l a) (c : Children RAMMachine)
    (h : ElementAt l a s 890 cur last xs ys q mark n) :
    ∃ t, Route engine .linuxRV a.b c ((firstGroupMarkLog a.b).map Observation.step) s t ∧
      ElementAt l a t 894 cur last xs ys {q with x25519 := true} mark n := by
  have v := h.val.scan
  have f := v.exit
  have p0 := f.pc
  obtain ⟨r0,p1⟩ := one_ori e p0 (src := 21) (dst := 21)
    (by decide +kernel) (inst890 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall]) _ v.flags 32 rfl
  let u := regStep l.actualEntry 890 s 21 (indicators q ||| 32)
  change At (a := a) l u 894 at p1
  have events : [observe (address l.actualEntry 890) 890 s] =
      firstGroupMarkLog a.b := by rw [← e.located.entry];rfl
  have path := r0.path
  rw [events] at path
  have live : ScanAt l a u 894 {q with x25519 := true} mark := by
    have flags : HasWord u 21 (indicators {q with x25519 := true}) := by
      rw [OfferList.groupFlag]
      exact word_set (validReg _ (by decide)) _
    exact ⟨⟨p1,f.sp.regKeep (by decide),f.bank⟩,v.outside,v.deferred,v.conn.regKeep (by decide),
      v.limit.regKeep (by decide),v.work.regKeep (by decide),v.tls.regKeep (by decide),
      v.base.regKeep (by decide),v.key.regKeep (by decide),v.group.regKeep (by decide),flags,v.params⟩
  have w10 : HasWord u 10 cur := h.val.next.regKeep (by decide)
  have w11 : HasWord u 11 (BitVec.ofNat 64 n) := h.val.value.regKeep (by decide)
  have w19 : HasWord u 19 last := h.val.limit.regKeep (by decide)
  have w23 : HasWord u 23 last := h.endPtr.regKeep (by decide)
  exact ⟨_,.block path (firstGroupMarkScope e),⟨live,h.val.input,w10,w11,h.val.bound,w19⟩,w23⟩

def secondGroupMarkLog (b : Buffers) : List Event :=
  [⟨address b.entry 900,fetchWidth (address b.entry 900) 900,[]⟩,
   ⟨address b.entry 904,fetchWidth (address b.entry 904) 904,[]⟩]

theorem secondGroupMarkScope (e : Loaded l a) : Scoped .linuxRV a.b (secondGroupMarkLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 900)
    (by change 900 + _ ≤ 1482;have := (fw 900).2;omega) (fw 900).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 904)
    (by change 904 + _ ≤ 1482;have := (fw 904).2;omega) (fw 904).1 noAccess) ?_
  exact .empty

theorem secondGroupMark (e : Loaded l a) (c : Children RAMMachine)
    (h : ElementAt l a s 900 cur last xs ys q mark n) :
    ∃ t, Route engine .linuxRV a.b c ((secondGroupMarkLog a.b).map Observation.step) s t ∧
      ElementAt l a t 824 cur last xs ys {q with p256 := true} mark n := by
  have v := h.val.scan
  have f := v.exit
  have p0 := f.pc
  obtain ⟨r0,p1⟩ := one_ori e p0 (src := 21) (dst := 21)
    (by decide +kernel) (inst900 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall]) _ v.flags 64 rfl
  let u := regStep l.actualEntry 900 s 21 (indicators q ||| 64)
  change At (a := a) l u 904 at p1
  obtain ⟨r1,p2⟩ := one_jal e p1 (dest := 824) (by decide +kernel)
    (inst904 u (e.controls _ p1.frame).2.1) (-80) rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 900) 900 s,observe (address l.actualEntry 904) 904 u] =
      secondGroupMarkLog a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append r1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have live : ScanAt l a u 904 {q with p256 := true} mark := by
    have flags : HasWord u 21 (indicators {q with p256 := true}) := by
      rw [OfferList.p256Flag]
      exact word_set (validReg _ (by decide)) _
    exact ⟨⟨p1,f.sp.regKeep (by decide),f.bank⟩,v.outside,v.deferred,v.conn.regKeep (by decide),
      v.limit.regKeep (by decide),v.work.regKeep (by decide),v.tls.regKeep (by decide),
      v.base.regKeep (by decide),v.key.regKeep (by decide),v.group.regKeep (by decide),flags,v.params⟩
  have w10 : HasWord u 10 cur := h.val.next.regKeep (by decide)
  have w11 : HasWord u 11 (BitVec.ofNat 64 n) := h.val.value.regKeep (by decide)
  have w19 : HasWord u 19 last := h.val.limit.regKeep (by decide)
  have w23 : HasWord u 23 last := h.endPtr.regKeep (by decide)
  exact ⟨_,.block path (secondGroupMarkScope e),⟨live.jump p2,h.val.input,w10.jump,w11.jump,h.val.bound,w19.jump⟩,w23.jump⟩

end Quic.OnClientHello.RISCV64.Inner
