import Proofs.QuicOnClientHelloRISCV64KeyLoadSites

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

variable {payload : Wire} {tag : Nat}

def loadGroupLog (b : Buffers) : List Event :=
  [⟨address b.entry 1098,fetchWidth (address b.entry 1098) 1098,[(.read,cell .linuxRV b 144,8)]⟩]

theorem loadGroupScope (e : Loaded l a) : Scoped .linuxRV a.b (loadGroupLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1098)
    (by change 1098 + _ ≤ 1482;have := (fw 1098).2;omega) (fw 1098).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 144,8))
      (show reads .linuxRV a.b (cell .linuxRV a.b 144) 8 from
        .inr (.inr (.inl (g.frameRead (d := 144) (by decide) (by decide))))))) ?_
  exact .empty

structure GroupAt (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (off : Nat)
    (cur last : Address) (payload xs ys : Wire) (q : Offers) (mark : Address) (tag : Nat) : Prop where
  data : KeyAt l a s off cur last payload xs ys q mark
  code : HasWord s 5 (BitVec.ofNat 64 tag)
  small : tag < 65536

theorem loadGroup (e : Loaded l a) (c : Children RAMMachine)
    (h : KeyAt l a s 1098 cur last payload xs ys q mark)
    (stored : TagAt a s tag) (small : tag < 65536) :
    ∃ t, Route engine .linuxRV a.b c ((loadGroupLog a.b).map Observation.step) s t ∧
      GroupAt l a t 1100 cur last payload xs ys q mark tag := by
  have g := h.scan
  have f := g.exit
  obtain ⟨r,pos⟩ := one_load8 e f.pc (src := 2) (dst := 5) (by decide +kernel)
    (inst1098 s (e.controls _ f.pc.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ f.sp 144 rfl
    (cell .linuxRV a.b 144) rfl
    ⟨by decide,(wordSlot e.geometry (d := 144) (by decide) (by decide)).1.2.1,
      .inr (.inr (.inl (e.geometry.frameRead (d := 144) (by decide) (by decide))))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have key : mappedBytes (mapping a s) (cell .linuxRV a.b 144) 8 = BitVec.ofNat 64 tag := by
    rw [mappedWord (e.geometry.frameFit (d := 144) (by decide))
      (show bytes a s = bytes a s from rfl)]
    exact stored
  rw [key] at r pos
  let t := regStep l.actualEntry 1098 s 5 (BitVec.ofNat 64 tag)
  change At (a := a) l t 1100 at pos
  have path : Path engine .linuxRV a.b (loadGroupLog a.b) s t := by
    have eq : reg s .x2 + 144 = cell .linuxRV a.b 144 := by rw [reg2 f.sp];rfl
    unfold loadGroupLog
    rw [e.located.entry,← eq]
    exact r.path
  exact ⟨t,.block path (loadGroupScope e),⟨g.afterReg pos (by decide),h.input,h.start.regKeep (by decide),
    h.size.regKeep (by decide),h.limit.regKeep (by decide),h.endPtr.regKeep (by decide),
    h.next.regKeep (by decide),h.bound⟩,word_set (validReg _ (by decide)) _,small⟩

end Quic.OnClientHello.RISCV64.Inner
