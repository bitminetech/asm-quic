import Proofs.QuicOnClientHelloRISCV64MatchFlagSites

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
open Quic.OnEE (word_read malformed)
variable {q : Offers} {mark cur last : Address} {xs ys : Wire} {hi lo : UInt8} {n : Nat}

def signatureMarkLog (b : Buffers) : List Event :=
  [⟨address b.entry 1220,fetchWidth (address b.entry 1220) 1220,[]⟩,
   ⟨address b.entry 1224,fetchWidth (address b.entry 1224) 1224,[]⟩]

theorem signatureMarkScope (e : Loaded l a) : Scoped .linuxRV a.b (signatureMarkLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1220)
    (by change 1220 + _ ≤ 1482;have := (fw 1220).2;omega) (fw 1220).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1224)
    (by change 1224 + _ ≤ 1482;have := (fw 1224).2;omega) (fw 1224).1 noAccess) ?_
  exact .empty

theorem signatureMark (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 1220 cur xs q mark) :
    ∃ t, Route engine .linuxRV a.b c ((signatureMarkLog a.b).map Observation.step) s t ∧
      LoopAt l a t 458 cur xs (Matcher.set q .signature) mark := by
  have v := h.scan
  have f := v.exit
  have p0 := f.pc
  obtain ⟨r0,p1⟩ := one_ori e p0 (src := 21) (dst := 21)
    (by decide +kernel) (inst1220 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall]) _ v.flags 4 rfl
  let u := regStep l.actualEntry 1220 s 21 (indicators q ||| 4)
  change At (a := a) l u 1224 at p1
  obtain ⟨r1,p2⟩ := one_jal e p1 (dest := 458) (by decide +kernel)
    (inst1224 u (e.controls _ p1.frame).2.1) (-766) rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 1220) 1220 s,observe (address l.actualEntry 1224) 1224 u] =
      signatureMarkLog a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append r1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have live : ScanAt l a u 1224 (Matcher.set q .signature) mark := by
    have flags : HasWord u 21 (indicators (Matcher.set q .signature)) := by
      rw [Matcher.flags .signature q]
      exact word_set (validReg _ (by decide)) _
    exact ⟨⟨p1,f.sp.regKeep (by decide),f.bank⟩,v.outside,v.deferred,v.conn.regKeep (by decide),
      v.limit.regKeep (by decide),v.work.regKeep (by decide),v.tls.regKeep (by decide),
      v.base.regKeep (by decide),v.key.regKeep (by decide),v.group.regKeep (by decide),flags,v.params⟩
  have cursor : HasWord u 19 cur := h.cursor.regKeep (by decide)
  exact ⟨_,.block path (signatureMarkScope e),live.jump p2,h.input,cursor.jump⟩

def alpnMarkLog (b : Buffers) : List Event :=
  [⟨address b.entry 1286,fetchWidth (address b.entry 1286) 1286,[]⟩,
   ⟨address b.entry 1290,fetchWidth (address b.entry 1290) 1290,[]⟩]

theorem alpnMarkScope (e : Loaded l a) : Scoped .linuxRV a.b (alpnMarkLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1286)
    (by change 1286 + _ ≤ 1482;have := (fw 1286).2;omega) (fw 1286).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1290)
    (by change 1290 + _ ≤ 1482;have := (fw 1290).2;omega) (fw 1290).1 noAccess) ?_
  exact .empty

theorem alpnMark (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 1286 cur xs q mark) :
    ∃ t, Route engine .linuxRV a.b c ((alpnMarkLog a.b).map Observation.step) s t ∧
      LoopAt l a t 458 cur xs (Matcher.set q .alpn) mark := by
  have v := h.scan
  have f := v.exit
  have p0 := f.pc
  obtain ⟨r0,p1⟩ := one_ori e p0 (src := 21) (dst := 21)
    (by decide +kernel) (inst1286 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall]) _ v.flags 8 rfl
  let u := regStep l.actualEntry 1286 s 21 (indicators q ||| 8)
  change At (a := a) l u 1290 at p1
  obtain ⟨r1,p2⟩ := one_jal e p1 (dest := 458) (by decide +kernel)
    (inst1290 u (e.controls _ p1.frame).2.1) (-832) rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 1286) 1286 s,observe (address l.actualEntry 1290) 1290 u] =
      alpnMarkLog a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append r1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have live : ScanAt l a u 1290 (Matcher.set q .alpn) mark := by
    have flags : HasWord u 21 (indicators (Matcher.set q .alpn)) := by
      rw [Matcher.flags .alpn q]
      exact word_set (validReg _ (by decide)) _
    exact ⟨⟨p1,f.sp.regKeep (by decide),f.bank⟩,v.outside,v.deferred,v.conn.regKeep (by decide),
      v.limit.regKeep (by decide),v.work.regKeep (by decide),v.tls.regKeep (by decide),
      v.base.regKeep (by decide),v.key.regKeep (by decide),v.group.regKeep (by decide),flags,v.params⟩
  have cursor : HasWord u 19 cur := h.cursor.regKeep (by decide)
  exact ⟨_,.block path (alpnMarkScope e),live.jump p2,h.input,cursor.jump⟩

end Quic.OnClientHello.RISCV64
